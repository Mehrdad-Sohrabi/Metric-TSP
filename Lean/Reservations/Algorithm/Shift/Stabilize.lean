import Shift.Odd

/-! # Agreement with the final reservation on a growing suffix -/
namespace Reservations.ShiftMachine.OddChoice
open MetricTSP TSPGap Finset Bands
open RecursiveTSP.Pricing hiding Edges

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hx : x ∈ TSPGap.subtourLP n} {P : Schedules d hx} {es fs bad : Edges} {ls : Table}
  {T : Prim.Links n} {Q : P.Realized T} {i j : Fin P.m} {r : LabelsRow}
  {e : Sym2 (Fin n)} (o : OddChoice Q)

def Agrees (k : ℕ) (fs : Edges) (ls : Table) : Prop :=
  ∀ r ∈ ls, ∀ i, Actual Q r i → P.m ≤ i.val + k → Names (forecast fs r) (o.R i)

lemma names_either (fs : Edges) (hr : Actual Q r i) :
    Names (forecast fs r) (Q.plan.a i) ∨ Names (forecast fs r) (Q.plan.b i) := by
  unfold forecast
  split
  · exact .inl hr.2.1
  · exact .inr hr.2.2.1

lemma later (he : mask Q i e) (hc : e = Q.plan.a j ∨ e = Q.plan.b j) : i < j := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact h
  · rcases hc with rfl|rfl
    · exact (he.2 rfl).elim
    · exact (Q.plan.away _ he.1).elim
  obtain ⟨ha,hb⟩ := Q.plan.earlier j i h
  rcases hc with rfl|rfl
  · exact (ha he.1).elim
  · exact (hb he.1).elim

lemma held_witness (h : e ∈ o.held) :
    ∃ j, e = o.R j ∧ (e = Q.plan.a j ∨ e = Q.plan.b j) := by
  obtain ⟨j,_,rfl⟩ := mem_copies.mp h
  exact ⟨j,rfl,(o.swapped j).elim (fun h => .inr h.2) (fun h => .inl h.2)⟩

lemma predicts {k : ℕ} (hls : ListsPlan Q ls) (h : o.Agrees k fs ls)
    (he : ∀ j, e = Q.plan.a j ∨ e = Q.plan.b j → P.m ≤ j.val+k) :
    Sym2.map Fin.val e ∈ (ls.map (forecast fs)).map Join.label ↔ e ∈ o.held := by
  constructor
  · intro hm
    obtain ⟨a,ha,ha'⟩ := List.mem_map.mp hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj⟩ := hls.1 r hr
    have hn : Names (forecast fs r) e := ha'
    have hle := he j ((names_either fs hj).imp hn.injective hn.injective)
    rw [hn.injective (h _ hr _ hj hle)]
    exact o.R_mem j
  · intro hm
    obtain ⟨j,hj,ha⟩ := o.held_witness hm
    obtain ⟨r,hr,hj'⟩ := hls.2 j
    rw [hj]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,hr,rfl⟩,h _ hr _ hj' (he j ha)⟩

lemma forecast_project (hr : Actual Q r i) (ht : Represents es T.val)
    (h : ∀ e, mask Q i e → (Sym2.map Fin.val e ∈ bad.map Join.label ↔ e ∈ o.held)) :
    Names (forecast (project es bad) r) (o.R i) := by
  apply o.forecast_exact hr
  rw [project,List.filter_filter,← o.mask_filter]
  apply repr_length
  apply filter_repr ht
  intro a e _ he
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,he.uses,
    outside_iff hr he,mask]
  by_cases hh : mask Q i e
  · rw [h _ hh]
  · unfold mask at hh
    tauto

theorem stabilized (hr : Represents es T.val) (hls : ListsPlan Q ls) (k : ℕ) :
    o.Agrees (k+1) (current (es,ls) k) ls := by
  induction k with
  | zero =>
    intro r _ i hi hbound
    apply o.forecast_project hi hr
    intro e he
    refine iff_of_false (by simp) ?_
    intro hm
    obtain ⟨j,_,hj⟩ := o.held_witness hm
    have := later he hj
    omega
  | succ k ih =>
    intro r _ i hi hbound
    rw [current,Function.iterate_succ_apply',pass]
    apply o.forecast_project hi hr
    intro e he
    exact o.predicts hls ih (fun j hj => by have := later he hj; omega)

end Reservations.ShiftMachine.OddChoice
