import Shift.Regions

/-! # Interval links and LP mass between two children -/

namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset

def existsHit {α : Type} (l : List α) (p : α → Bool) := !((l.filter p).isEmpty)

lemma existsHit_iff {α : Type} {l : List α} {p : α → Bool} :
    existsHit l p = true ↔ ∃ b ∈ l, p b = true := by
  have he (t : List α) : (!t.isEmpty) = true ↔ ∃ b, b ∈ t := by
    cases t with
    | nil => simp
    | cons b t => exact iff_of_true rfl ⟨b,List.mem_cons_self ..⟩
  simp only [existsHit,he,List.mem_filter]

def between (U V : Node) (e : Prim.Pair) :=
  (U.contains e.1 && V.contains e.2) || (U.contains e.2 && V.contains e.1)

def joins (q : Cells.Query) (U V : Node) (e : Prim.Pair) :=
  between U V e && Cells.edge q e.1 e.2

def link (q : Cells.Query) (U V : Node) :=
  U != V && existsHit (Prim.pairs (Cells.count q)) (joins q U V)

def together (p : Raw) (U V : Node) :=
  Cells.mass (Prim.cities (normalize p.1)) p.2 (between U V)

def border (p : Raw) (U : Node) := Cells.measure (p,((0,0),U,[]))

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {q : Cells.Query} {R : Bands.Region d} {U V : Node} {xs : List ℚ}

structure Context (q : Cells.Query) (R : Bands.Region d) : Prop where
  metric : Metric c
  instance_eq : q.1 = input c
  upper : (q.2 : ℝ) = d.s (R.level+1)

lemma between_iff (U V : Node) (i j : Fin n) :
    between U V (i.val,j.val) = true ↔ s(i,j) ∈ betweenEdges (decode n U) (decode n V) := by
  simp only [between,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    mem_betweenEdges_pair,mem_decode]

lemma all_pairs_iff {i j : ℕ} : (i,j) ∈ Prim.pairs n ↔ i < n ∧ j < n := by
  simp [Prim.pairs,List.mem_flatMap,List.mem_map]

lemma link_iff (hq : Context q R) (hu : Valid n U) (hv : Valid n V) :
    link q U V = true ↔ R.graph.Adj (decode n U) (decode n V) := by
  have hdiff : U ≠ V ↔ decode n U ≠ decode n V :=
    not_congr ⟨fun h => congrArg _ h,decode_inj hu hv⟩
  have hq' : q = (input c,q.2) := Prod.ext hq.instance_eq rfl
  have hn : Cells.count q = n := by rw [hq',Cells.count_input]
  have he (i j : Fin n) : Cells.edge q i.val j.val = true ↔
      s(i,j) ∈ d.F (R.level+1) := by
    rw [hq',Cells.edge_iff hq.metric,TSPGap.edgeGraph_adj,hq.upper]
    refine and_iff_left_of_imp ?_
    intro hm
    exact Sym2.mk_isDiag_iff.not.mp (mem_completeEdges.mp (mem_filter.mp hm).1)
  rw [link,Bool.and_eq_true,bne_iff_ne,hdiff,existsHit_iff,hn]
  change _ ↔ _ ∧ (betweenEdges (decode n U) (decode n V) ∩ d.F (R.level+1)).Nonempty
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨a,b⟩,hm,h⟩
    obtain ⟨ha,hb⟩ := all_pairs_iff.mp hm
    let i : Fin n := ⟨a,ha⟩
    let j : Fin n := ⟨b,hb⟩
    obtain ⟨ha',hb'⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨s(i,j),mem_inter.mpr ⟨(between_iff _ _ i j).mp ha',(he i j).mp hb'⟩⟩
  · rintro ⟨e,he'⟩
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨ha,hb⟩ := mem_inter.mp he'
      exact ⟨_,all_pairs_iff.mpr ⟨i.isLt,j.isLt⟩,
        Bool.and_eq_true _ _ |>.mpr ⟨(between_iff ..).mpr ha,(he i j).mpr hb⟩⟩

lemma together_eq (c : Prices n)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (h : Disjoint (decode n U) (decode n V)) :
    (together (input c,xs) U V : ℝ) =
      pairSum (edgeVec n xs) (decode n U) (decode n V) := by
  have he : betweenEdges (decode n U) (decode n V) ⊆ completeEdges (Fin n) := by
    intro e hm
    induction e using Sym2.ind with
    | _ i j =>
      apply mem_completeEdges_mk.mpr
      intro hij
      subst j
      rcases mem_betweenEdges_pair.mp hm with h'|h' <;> exact disjoint_left.mp h h'.1 h'.2
  dsimp only [together]
  rw [normalize_input,Prim.cities_correct,Cells.mass_correct hl hx _
    (fun e => e ∈ betweenEdges (decode n U) (decode n V))
    (fun i j _ => between_iff _ _ i j),← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr he,sum_betweenEdges _ h]

lemma border_eq (hn : 0 < n) (c : Prices n)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) (U : Node) :
    (border (input c,xs) U : ℝ) = TSPGap.cutSum (edgeVec n xs) (decode n U) :=
  shore_mass hn c U hl hx

lemma decode_flatten (n : ℕ) (L : Nodes) :
    decode n L.flatten = (family n L).biUnion id := by
  ext v
  rw [mem_decode,List.mem_flatten,mem_biUnion]
  constructor
  · rintro ⟨U,hU,hv⟩
    exact ⟨decode n U,decode_mem n hU,mem_decode.mpr hv⟩
  · rintro ⟨U,hU,hv⟩
    obtain ⟨A,hA,rfl⟩ := mem_family.mp hU
    exact ⟨A,hA,mem_decode.mp hv⟩

end Reservations.ShiftMachine
