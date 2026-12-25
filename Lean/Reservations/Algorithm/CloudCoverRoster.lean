import CloudCoverAllocation

/-! Row semantics do not rely on the order of children, copies,
or adjacency pairs. This permits the hierarchy to be supplied by a
list algorithm whose ordering differs from the proof's enumeration. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical SmallCut
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
variable {n : ℕ}

structure SameNode (a b : Node) : Prop where
  name : a.1 = b.1
  kids : a.2.1.Perm b.2.1
  adj : ∀ x, x ∈ a.2.2.1 ↔ x ∈ b.2.2.1
  wires : a.2.2.2.Perm b.2.2.2

theorem SameNode.keys {a b : Node} (h : SameNode a b) : (keysAt a).Perm (keysAt b) := by
  unfold keysAt
  rw [h.name]
  exact (h.kids.cons 0).flatMap fun _ _ => h.kids.flatMap fun _ _ =>
    h.kids.flatMap fun _ _ => h.kids.map _

theorem total_perm (v : Fin n → ℝ) {L M : List ℕ} (h : L.Perm M) :
    total v L = total v M := by
  refine sum_congr rfl fun i _ => ?_
  have hm : marks L i.val = marks M i.val :=
    congrArg (Nat.cast : ℕ → ℤ) (h.filter (fun j => j == i.val)).length_eq
  rw [hm]

theorem perm_forall {α : Type} {L M : List α} (h : L.Perm M) {R S : α → Prop}
    (eq : ∀ x ∈ L, R x ↔ S x) : (∀ x ∈ L, R x) ↔ ∀ x ∈ M, S x := by
  constructor
  · intro ok x hx
    have hm := h.mem_iff.mpr hx
    exact (eq x hm).mp (ok x hm)
  exact fun ok x hx => (eq x hx).mpr (ok x (h.mem_iff.mp hx))

theorem structural_row (v : Fin n → ℝ) {r s : Sparse}
    (hp : r.1.Perm s.1) (hn : r.2.1.Perm s.2.1) (h : r.2.2 = s.2.2) :
    satisfies v (row n r) ↔ satisfies v (row n s) := by
  change satisfies v (row n (r.1,r.2.1,r.2.2)) ↔ satisfies v (row n (s.1,s.2.1,s.2.2))
  rw [sparse_iff,sparse_iff,total_perm v hp,total_perm v hn,h]

theorem SameNode.frames {a c : Node} (h : SameNode a c) (A : Roster)
    (w t : ℕ) (v : Fin n → ℝ) :
    ValidRows v (frame (stamp A a w t)) ↔ ValidRows v (frame (stamp A c w t)) := by
  let F := stamp A a w t
  let G := stamp A c w t
  have child : F.1.1.Perm G.1.1 := h.kids
  have wires : F.1.2.2.Perm G.1.2.2 := h.wires
  have he (i) (hi : i ∈ F.1.1) (j) (hj : j ∈ F.1.1) :
      findSlot F i j = findSlot G i j := by
    exact (stamped A a w t hi hj).trans
      ((congrArg (fun x => position A (x,(w,t),i,j)) h.name).trans
        (stamped A c w t (child.mem_iff.mp hi) (child.mem_iff.mp hj)).symm)
  have hline (i) (hi : i ∈ F.1.1) : (line F i).Perm (line G i) := by
    unfold line
    rw [List.map_congr_left (he i hi)]
    exact child.map _
  have hcol (j) (hj : j ∈ F.1.1) : (column F j).Perm (column G j) := by
    unfold column
    rw [List.map_congr_left (fun i hi => he i hi j hj)]
    exact child.map _
  have all : (entire F).Perm (entire G) := child.flatMap hline
  have vol : volume F = volume G := by rw [volume,volume,child.length_eq];rfl
  have wall : F.2.1 = G.2.1 := rfl
  have hc (i j : ℕ) : cap F i j = cap G i j := by
    have eq : (F.1.2.1.contains (j,i)) = (G.1.2.1.contains (j,i)) :=
      Bool.eq_iff_iff.mpr (by simpa only [F,G,stamp,List.contains_iff_mem] using h.adj (j,i))
    rw [cap,cap,eq,wall]
    rfl
  change ValidRows v (frame F) ↔ ValidRows v (frame G)
  simp only [ValidRows,frame,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine and_congr (and_congr (and_congr ?_ ?_) ?_) ?_
  · exact perm_forall child fun i hi => perm_forall child fun j hj => by
      simp only [cell,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
        he i hi j hj,hc,wall]
      exact and_congr Iff.rfl (structural_row v (List.Perm.refl _) (wires.flatMap_right _) rfl)
  · exact perm_forall child fun i hi =>
      structural_row v (hline i hi) (wires.flatMap_right _) rfl
  · exact perm_forall child fun j hj =>
      structural_row v (hcol j hj) (List.Perm.refl _) rfl
  · exact and_congr (structural_row v all (List.Perm.refl _) vol)
      (structural_row v (List.Perm.refl _) all (congrArg Neg.neg vol))

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.SameNode.frames
end

/-! Equivalence of valid network enumerations and the reference
enumeration at the level of feasible LP sets. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi SmallCut
set_option maxHeartbeats 1650000
set_option maxRecDepth 7600
variable {P C : Type} {V : P → Type} [Fintype P] [Fintype C]
  [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
  {adj : ∀ p, V p → V p → Prop} {arcs : LocalArcs V C}
  {m n : ℕ} {a : C ≃ Fin m} {u : P → ℕ} {r : ∀ p, V p → ℕ}

theorem names_bijective (a : C ≃ Fin m)
    (adj : ∀ p, V p → V p → Prop) (arcs : LocalArcs V C)
    (hu : Function.Injective u) (hr : ∀ p, Function.Injective (r p)) 
    {L : List Key} (hL : L.Perm (keys (agenda a u r adj arcs))) :
    ∃ e : Coord V C ≃ Fin (m + L.length),
      (∀ i, ordinal e i = (a i).val) ∧
      (∀ q, (e (.inr q)).val = position (m,L) (token u r q)) := by
  have mem (q : Pipe V) : token u r q ∈ L := hL.mem_iff.mpr (contains_token q)
  let f : Coord V C → Fin (m + L.length) := Sum.elim
    (fun i => Fin.castAdd L.length (a i))
    (fun q => Fin.natAdd m ⟨_,List.idxOf_lt_length_of_mem (mem q)⟩)
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (a.injective (Fin.ext (congrArg (fun z : Fin (m+L.length) => z.val) h)))
    · have ne := congrArg Fin.val h
      change (a i).val = m + L.idxOf (token u r j) at ne
      omega
    · have ne := congrArg Fin.val h
      change m + L.idxOf (token u r i) = (a j).val at ne
      omega
    · have eq := congrArg Fin.val h
      change m + L.idxOf (token u r i) = m + L.idxOf (token u r j) at eq
      exact congrArg Sum.inr (token_inj hu hr (key_inj (mem i) (mem j) (Nat.add_left_cancel eq)))
  have count : Fintype.card (Coord V C) = Fintype.card (Fin (m+L.length)) := by
    have hc : Fintype.card C = m := by simpa using Fintype.card_congr a
    rw [Fintype.card_fin,Fintype.card_sum,hc]
    exact congrArg (m+·) (hL.length_eq.trans (keys_count a u r adj arcs)).symm
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,count⟩),
    fun _ => rfl, fun _ => rfl⟩



structure SameSchedule (Q : Schedule) (c : Circuit) (f : P → Node) where
  links : Q.1.1.Perm c.1
  dirs : Q.1.2.Perm c.2
  read : P → Node
  nodes : Q.2.Perm ((univ : Finset P).toList.map read)
  same : ∀ p, SameNode (read p) (f p)

namespace SameSchedule
variable {Q : Schedule} {c : Circuit} {f : P → Node} (h : SameSchedule Q c f)
include h

theorem tokens :
    (keys Q.2).Perm (keys ((univ : Finset P).toList.map f)) := by
  unfold keys
  apply (h.nodes.flatMap_right _).trans
  simp only [List.flatMap_map]
  exact List.Perm.flatMap_left _ fun i _ => (h.same i).keys

theorem initial_eq (v : Fin n → ℝ) : ValidRows v (initial Q.1) ↔ ValidRows v (initial c) := by
  simp only [ValidRows,initial,List.forall_mem_append,List.forall_mem_map]
  exact and_congr (perm_forall h.links fun _ _ => Iff.rfl) (perm_forall h.dirs fun _ _ =>
    structural_row v (List.Perm.refl _) (h.links.flatMap_right _) rfl)

theorem rows_eq (A : Roster) :
    feasible n ((build (Q.1,Q.2.flatMap (roll A))).map (row n)) =
      feasible n ((build (c,((univ : Finset P).toList.map f).flatMap (roll A))).map (row n)) := by
  ext v
  simp only [feasible,Set.mem_ofPred_eq,build,List.forall_mem_map,List.forall_mem_append,
    List.forall_mem_flatMap]
  refine and_congr (h.initial_eq v) ?_
  apply Iff.trans (perm_forall h.nodes (S := fun N =>
    ∀ F ∈ roll A N, ValidRows v (frame F)) fun _ _ => Iff.rfl)
  simp only [List.forall_mem_map,roll,List.forall_mem_flatMap]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  exact perm_forall ((h.same p).kids.cons 0) fun w _ =>
    perm_forall (h.same p).kids fun t _ => (h.same p).frames A w t v

end SameSchedule

variable {D : Type} [Fintype D] [DecidableEq D] {d : D → ℕ} {target : C → Option D}
  {S : ∀ p, Finset (Test (V p))}

theorem schedule_spec {solve : Solver} (hs : Exact solve)
    (hu : Function.Injective u) (hd : Function.Injective d) (hr : ∀ p, Function.Injective (r p))
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    (opt : BoundedOptima (instanceSet S arcs target))
    (xs : List ℚ) (a : C ≃ Fin xs.length) (nn : 0 ≤ readCopies a xs)
    {Q : Schedule} (h : SameSchedule Q (circuit a d target) (parentNode a u r adj arcs)) :
    let x := readCopies a (compute solve (Q,xs))
    Digits x ∧ TDI.minimizes (instanceSet S arcs target) (readCopies a xs) x := by
  obtain ⟨e,hc,hp⟩ := names_bijective a adj arcs hu hr h.tokens
  have front : Front e xs := by
    refine ⟨fun i => by rw [hc]; exact (a i).isLt,fun q => ?_⟩
    rw [hp]
    exact Nat.le_add_right _ _
  have read (ys : List ℚ) : readCopies a ys = original e ys := by
    funext i
    rw [readCopies,original,hc]
  rw [read] at nn
  dsimp only
  rw [read,read]
  exact answer_equiv hs allTests opt front nn ((h.rows_eq _).trans (allocation hd hr hc hp adj arcs target))

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.schedule_spec
