import Shift.Indices

/-!
# Actual replacement labels, allowed sets and test shores

The replacement is the cheaper of the reserved label and the computed
repair. Its original cost is bounded by the smaller of their costs in
any dominating price vector. No rational representation of this latter
vector is required to make the choice.
-/
namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset Bands

def permittedEdges (n : ℕ) (r : LabelsRow) :=
  (Prim.pairs n).filter (between r.1.2.2.1.1 r.1.2.2.2.flatten)

def replacement (m : MatrixInput) (fs : Edges) (r : LabelsRow) :=
  let old := forecast fs r
  if value m old ≤ value m r.2.2.2 then old else r.2.2.2

def source (m : MatrixInput) (fs : Edges) (r : LabelsRow) : Price.Source :=
  (replacement m fs r,r.1.2.2.1.1,permittedEdges (Prim.cities (normalize m)) r)

def tests (m : MatrixInput) (b : Bundle) :=
  (indexed b.2.2.1).map (source m b.2.2.2)

def finishTour (p : MatrixInput × Bundle) :=
  Price.run (p.1,p.2.2.2.2,tests p.1 p.2)

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hx : x ∈ TSPGap.subtourLP n} {P : Schedules d hx} {T : Prim.Links n}
  {Q : P.Realized T} {i : Fin P.m} {r : LabelsRow} {fs : Edges}
  {a : Prim.Pair} {e : Sym2 (Fin n)}

lemma names_ends (h : Names a e) :
    ∃ u v : Fin n, a = (u.val,v.val) ∧ s(u,v) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(a.1,a.2) = s(u.val,v.val) at h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨u,v,Prod.ext h₁ h₂,rfl⟩
    · exact ⟨v,u,Prod.ext h₁ h₂,Sym2.eq_swap⟩

lemma named_value (hc : Metric c) (h : Names a e) : value (input c) a = c e := by
  obtain ⟨u,v,rfl,rfl⟩ := names_ends h
  exact value_correct hc u v

lemma permittedEdges_eq (hr : Actual Q r i) :
    (univ.filter fun e : Sym2 (Fin n) =>
      Sym2.map Fin.val e ∈ (permittedEdges n r).map Join.label) = Q.plan.S i := by
  have hu : decode n r.1.2.2.1.1 = P.U i := congrArg Region.Step.U hr.1.2
  have hv := principal_eq hr.1
  simp only [Q.allowed,← hu,← hv]
  ext e
  rw [mem_filter,and_iff_right (mem_univ _),List.mem_map]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨u,v,rfl,rfl⟩ := names_ends (show Names p e from he)
    exact (between_iff ..).mp (List.mem_filter.mp hp).2
  · intro h
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨_,List.mem_filter.mpr ⟨all_pairs_iff.mpr ⟨u.isLt,v.isLt⟩,(between_iff ..).mpr h⟩,rfl⟩

def chosenLabel (o : OddChoice Q) (i : Fin P.m) :=
  if c (o.R i) ≤ c (Q.plan.alt i) then o.R i else Q.plan.alt i

lemma chosen_cases (o : OddChoice Q) (i : Fin P.m) :
    chosenLabel o i = o.R i ∨ chosenLabel o i = Q.plan.alt i := by
  unfold chosenLabel
  split <;> simp

lemma chosen_bound (o : OddChoice Q) (i : Fin P.m) {w : Vec n}
    (hw : ∀ e, realCost c e ≤ w e) :
    realCost c (chosenLabel o i) ≤ min (w (o.R i)) (w (Q.plan.alt i)) := by
  have he : realCost c (chosenLabel o i) = min (realCost c (o.R i)) (realCost c (Q.plan.alt i)) := by
    unfold chosenLabel realCost
    rw [← Rat.cast_min]
    split
    · rw [min_eq_left (by assumption)]
    · rw [min_eq_right (le_of_not_ge (by assumption))]
  exact he.trans_le (min_le_min (hw _) (hw _))

lemma replacement_names (hc : Metric c) (o : OddChoice Q) (hr : Actual Q r i)
    (hf : Names (forecast fs r) (o.R i)) :
    Names (replacement (input c) fs r) (chosenLabel o i) := by
  dsimp only [replacement]
  rw [named_value hc hf,named_value hc hr.2.2.2,chosenLabel]
  split
  · exact hf
  · exact hr.2.2.2

end Reservations.ShiftMachine
