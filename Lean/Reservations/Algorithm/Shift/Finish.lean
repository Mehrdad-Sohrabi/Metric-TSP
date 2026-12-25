import Shift.Stabilize
import Shift.ReserveTime

/-! # The computed forest has all required odd shores -/
namespace Reservations.ShiftMachine
open MetricTSP Finset Bands
open RecursiveTSP.Pricing hiding Edges

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hx : x ∈ TSPGap.subtourLP n} {P : Schedules d hx} {es : Edges} {ls : Table}
  {T : Prim.Links n} {Q : P.Realized T}

namespace OddChoice
variable (o : OddChoice Q)

include o in
lemma bound (hr : Represents es T.val) : P.m ≤ es.length := by
  rw [repr_length hr,← o.split_tree,Multiset.card_add,held,copies,Multiset.card_map,
    Finset.card_val,Finset.card_univ,Fintype.card_fin]
  exact Nat.le_add_left _ _

lemma forest (hr : Represents es T.val) (hls : ListsPlan Q ls)
    {k : ℕ} (hk : P.m ≤ k) : Represents (current (es,ls) k) o.kept := by
  rw [← o.omit_held]
  cases k with
  | zero =>
    apply filter_repr hr
    intro a e _ _
    have hn : e ∉ o.held := by
      intro h
      obtain ⟨i,_,_⟩ := o.held_witness h
      have := i.isLt
      omega
    simp [Price.uses,hn]
  | succ k =>
    rw [current,Function.iterate_succ_apply',pass]
    apply filter_repr hr
    intro a e _ he
    have h := o.predicts (e := e) hls (o.stabilized hr hls k) (fun j _ => by omega)
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,he.uses]
    exact h.not

lemma reserved (hr : Represents es T.val) (hls : ListsPlan Q ls) :
    Represents (reserve (es,ls)) o.kept ∧
      ∀ r ∈ ls, ∀ i, Actual Q r i → Names (forecast (reserve (es,ls)) r) (o.R i) := by
  have hk := o.bound hr
  exact ⟨o.forest hr hls hk,fun r h i hi =>
    o.stabilized hr hls es.length r h i hi (by omega)⟩

end OddChoice

theorem reserve_spec (hr : Represents es T.val) (hls : ListsPlan Q ls) :
    ∃ o : OddChoice Q, Represents (reserve (es,ls)) o.kept ∧
      ∀ r ∈ ls, ∀ i, Actual Q r i → Names (forecast (reserve (es,ls)) r) (o.R i) := by
  obtain ⟨K,R,hs,ho⟩ := Q.plan.reserve
  let o : OddChoice Q := ⟨K,R,hs,fun i => ho i (mem_univ _)⟩
  exact ⟨o,o.reserved hr hls⟩

end Reservations.ShiftMachine
