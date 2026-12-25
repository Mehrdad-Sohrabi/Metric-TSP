import PrimGridTime

/-!
# Exactly one output cell per connected component

Use the least vertex of each connected component as representative.
The number of emitted cells is one more than the number of edges at
or above the threshold in the executable minimum tree.
-/

namespace Reservations.Cells
open TSPGap SimpleGraph Finset Turing Turing.MultiTapeTM
open RecursiveTSP.Price

def root (p : Query) (i : ℕ) :=
  ((search p i).filter (fun j => decide (j < i))).isEmpty

def roots (p : Query) := (List.range (count p)).filter (root p)

def partition (p : Query) := (roots p).map (search p)

def forestData (p : Query) := (Prim.rationalTree p.1,partition p)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem root_poly : ComputableInPolyTime (fun p : Query × ℕ => root p.1 p.2)
    rootEnc encBool := by
  have hi := snd queryEnc encNat
  have hlt : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.2 < x.1))
      (encPair encNat encNat) encBool := binary_lt' (snd encNat encNat) (fst encNat encNat)
  exact (listIsEmpty' encNat).comp (filterWith hlt hi search_poly)

theorem roots_poly : ComputableInPolyTime roots queryEnc natEncoding :=
  filterWith root_poly id' (Join.range_poly.comp count_poly)

theorem partition_poly : ComputableInPolyTime partition queryEnc toursEncoding :=
  mapWith search_poly id' roots_poly

theorem forestData_poly : ComputableInPolyTime forestData queryEnc
    (encPair edgesEncoding toursEncoding) :=
  (Prim.tree_poly.comp (normalize_poly.comp (fst matrixEncoding encRat))).prod partition_poly
end

variable {n : ℕ} {c : Prices n} {a : ℚ}

lemma root_iff (hc : Metric c) (a : ℚ) (i : Fin n) :
    root (input c,a) i.val = true ↔ ∀ v : Fin n,
      (edgeGraph (low (realCost c) a)).Reachable i v → i ≤ v := by
  have he (l : List ℕ) : l.isEmpty = true ↔ l = [] := by cases l <;> simp
  rw [root,he,List.filter_eq_nil_iff]
  constructor
  · intro h v hv
    have hle := h v.val ((search_iff hc a i v).mpr hv)
    rw [decide_eq_true_eq] at hle
    exact le_of_not_gt hle
  · intro h j hj
    rw [decide_eq_true_eq]
    have hj' := (search_sublist c a i).subset hj
    let v : Fin n := ⟨j,List.mem_range.mp hj'⟩
    exact not_lt_of_ge (h v ((search_iff hc a i v).mp hj))

def reps (c : Prices n) (a : ℚ) :=
  (List.finRange n).filter (fun v => root (input c,a) v.val)

lemma roots_eq (c : Prices n) (a : ℚ) :
    roots (input c,a) = (reps c a).map Fin.val := by
  rw [roots,count_input,← List.map_coe_finRange_eq_range,List.filter_map]
  rfl

lemma mem_reps (hc : Metric c) (a : ℚ) (i : Fin n) :
    i ∈ reps c a ↔ ∀ v : Fin n,
      (edgeGraph (low (realCost c) a)).Reachable i v → i ≤ v := by
  rw [reps,List.mem_filter,and_iff_right (List.mem_finRange _),root_iff hc]

lemma unique_root (hc : Metric c) (a : ℚ)
    (C : (edgeGraph (low (realCost c) a)).ConnectedComponent) :
    ∃! i : Fin n, i ∈ reps c a ∧ (edgeGraph (low (realCost c) a)).connectedComponentMk i = C := by
  let G := edgeGraph (low (realCost c) a)
  let i := (compVerts C).min' (compVerts_nonempty C)
  have hi : G.connectedComponentMk i = C :=
    mem_compVerts.mp (min'_mem _ _)
  have hmin : ∀ v : Fin n, G.Reachable i v → i ≤ v := by
    intro v hv
    apply min'_le
    exact mem_compVerts.mpr ((ConnectedComponent.sound hv).symm.trans hi)
  refine ⟨i,⟨(mem_reps hc a i).mpr hmin, hi⟩, ?_⟩
  rintro j ⟨hj,hC⟩
  have hr : G.Reachable i j := ConnectedComponent.exact (hi.trans hC.symm)
  exact le_antisymm ((mem_reps hc a j).mp hj i hr.symm) (hmin j hr)

lemma partition_size (hc : Metric c) (a : ℚ) :
    (partition (input c,a)).length = numComp (low (realCost c) a) := by
  classical
  let G := edgeGraph (low (realCost c) a)
  let S := (reps c a).toFinset
  have hinj : Set.InjOn G.connectedComponentMk S := by
    intro i hi j hj hij
    exact (unique_root hc a (G.connectedComponentMk j)).unique
      ⟨List.mem_toFinset.mp hi,hij⟩ ⟨List.mem_toFinset.mp hj,rfl⟩
  have hfull : S.image G.connectedComponentMk = univ := by
    apply eq_univ_of_forall
    intro C
    obtain ⟨i,⟨hi,hC⟩,_⟩ := unique_root hc a C
    exact mem_image.mpr ⟨i,List.mem_toFinset.mpr hi,hC⟩
  have heq := card_image_of_injOn hinj
  rw [hfull,card_univ] at heq
  rw [partition,List.length_map,roots_eq,List.length_map]
  have hd : (reps c a).Nodup := (List.nodup_finRange _).filter _
  exact (List.toFinset_card_of_nodup hd).symm.trans heq.symm

def Describes (c : Prices n) (a : ℚ)
    (C : (edgeGraph (low (realCost c) a)).ConnectedComponent) (s : List ℕ) : Prop :=
  s.Sublist (List.range n) ∧ ∀ v : Fin n, v.val ∈ s ↔ v ∈ compVerts C

lemma search_describes (hc : Metric c) (a : ℚ) (i : Fin n) :
    Describes c a ((edgeGraph (low (realCost c) a)).connectedComponentMk i)
      (search (input c,a) i.val) := by
  refine ⟨search_sublist c a i,fun v => ?_⟩
  rw [search_iff hc,mem_compVerts,ConnectedComponent.eq]
  exact ⟨Reachable.symm, Reachable.symm⟩

theorem partition_spec (hc : Metric c) (a : ℚ) :
    (partition (input c,a)).length = numComp (low (realCost c) a) ∧
    (∀ C, ∃ s ∈ partition (input c,a), Describes c a C s) ∧
    (∀ s ∈ partition (input c,a), ∃ C, Describes c a C s) := by
  refine ⟨partition_size hc a, ?_, ?_⟩
  · intro C
    obtain ⟨i,⟨hi,hC⟩,_⟩ := unique_root hc a C
    rw [partition,roots_eq]
    exact ⟨_,List.mem_map.mpr ⟨i.val,List.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩,
      hC ▸ search_describes hc a i⟩
  · rw [partition,roots_eq]
    intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact ⟨_,search_describes hc a i⟩

theorem grid_machine :
    Machine queryEnc (encPair edgesEncoding toursEncoding) forestData ∧
    ∀ {k : ℕ}, 1 ≤ k → ∀ d : Prices k, Metric d → ∀ t : ℚ,
    let out := forestData (input d,t)
    ∃ T : Prim.Links k, Prim.Optimal d out.1 T ∧ IsKruskal (-(realCost d)) T ∧
      (∀ C, ∃ s ∈ out.2, Describes d t C s) ∧
      (∀ s ∈ out.2, ∃ C, Describes d t C s) ∧
      (edgeGraph (T ∩ low (realCost d) t)).Reachable =
        (edgeGraph (low (realCost d) t)).Reachable ∧
      ((T.filter (fun e => t ≤ realCost d e)).card : ℝ) = (out.2.length : ℝ) - 1 := by
  refine ⟨compile forestData_poly,?_⟩
  intro k hn d hd t
  obtain ⟨T,hT,hk,hr,hcount,_⟩ := Prim.rationalTree_grid hn hd
  obtain ⟨hsize,hall,hsound⟩ := partition_spec hd t
  refine ⟨T,hT,hk,hall,hsound,hr t,?_⟩
  dsimp only [forestData]
  rw [hsize]
  exact hcount t

end Reservations.Cells
