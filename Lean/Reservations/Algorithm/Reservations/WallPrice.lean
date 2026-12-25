import Reservations.WallThree
import Reservations.WallOverload
import Reservations.WallWidePool
import Reservations.HeadClear
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The base price and full advance budget on a concrete chain wall.
A live direction has passed only to descendants of its original
destination. Its link price therefore dominates the arrival price
of the wall. The excess is charged only on the flexible rows. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d) (L : d.Schedules hx)
    (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
    (root : Fin n) (rule : RetRule n) (z : ℝ)
local notation "K" => procKeep x root rule z
local notation "F" => Ret d hn (K) (procKeep_top x root rule z) (procKeep_single x root rule z)
local notation "por" => portionAt (T:=T) C L hc ht
variable {u : (Ret d hn (procKeep x root rule z) (procKeep_top x root rule z)
    (procKeep_single x root rule z)).Node}
  (w : (Ret d hn (procKeep x root rule z) (procKeep_top x root rule z)
    (procKeep_single x root rule z)).Child u) (P : d.Region) (hw : w.val.val = P.P)
  {a b : Fin P.children.card} (adj : (edgeGraph (C.tree P)).Adj a b)
local notation "M" => wall hn C L hc ht hT root rule z w P hw adj
local notation "S" => flexDirs hn C (por) root (aboveKeep (K) P.P) P.P P a b
local notation "sp" => arrival hc d.u P.P

theorem base_nn (hr : root ∉ P.P) : 0 ≤ sp :=
  (prices_nn hc (shift_ok d) (region_birth hc P (fun h => hr (h ▸ mem_univ _))).1).1

theorem price_mono {Q : d.Region} {U : Piece n} (hU : U ∈ Q.children) (sub : P.P ⊆ U) :
    sp ≤ Q.price := by
  by_cases hp : 0 < sp
  swap
  · exact (le_of_not_gt hp).trans (d.positive Q.level).le
  have proper : P.P ≠ univ := by
    intro top
    have e : U = univ := Subset.antisymm (subset_univ _) (top ▸ sub)
    exact (member_info (child_info hc Q hU).1).2 e
  obtain ⟨R,hR⟩ := child_exists (d:=d) hc (region_birth hc P proper).1 hp
  rw [(child_info hc _ hR).2]
  apply d.monotone
  by_contra bad
  obtain ⟨u,hu⟩ := P.upper.nonempty
  obtain ⟨low,incl⟩ := Q.mem_children.mp hU
  have step : Q.level + 1 ≤ R.level := by omega
  have e := Q.upper.mono (R.mem_children.mp hR).1 step (incl (sub hu)) hu
  exact Q.not_lower le_rfl ((Subset.antisymm incl (e.trans sub)) ▸ low)

theorem live_floor {r : HeadTripod.Rows C} (hr : r ∈ S) :
    sp ≤ ((C.fullPrescription T).links L hc ht).s (Fin.castAdd _ r.1) := by
  have active : r ∈ HeadTripod.active (T:=T) hn C L hc ht root (K) P :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2.1⟩
  have sub := HeadTripod.active_sub (T:=T) hn C L hc ht root (K) P active
  have dest : sideOf (paidAdj C r.1) r.2 ∈ (adjOf C r.1).parent.children := by
    cases r with
    | mk i b =>
      cases b
      · exact (adjOf C i).left
      exact (adjOf C i).right
  rw [paid_price]
  exact price_mono hc P dest sub

theorem floor (j : Fin (M).k) : sp ≤ ((C.fullPrescription T).links L hc ht).s ((M).dir j).1 :=
  live_floor hn C L hc ht root rule z P (a:=a) (b:=b) ((S).equivFin.symm j).property

theorem price_exact (hr : root ∉ P.P) :
    (M).budget3 sp = (Column.J:ℝ) * (sp * (cutSum x P.P - 2) +
      ∑ r ∈ S, HeadTripod.lands (T:=T) C L hc ht root r P.P *
        (((C.fullPrescription T).links L hc ht).s (Fin.castAdd _ r.1) - sp)) := by
  let g := fun r : HeadTripod.Rows C => HeadTripod.lands (T:=T) C L hc ht root r P.P *
    (((C.fullPrescription T).links L hc ht).s (Fin.castAdd _ r.1) - sp)
  have fee :
      (∑ j, (Column.J:ℝ) * (((C.fullPrescription T).links L hc ht).s ((M).dir j).1 - sp) * (M).mass j) =
        (Column.J:ℝ) * ∑ r ∈ S, g r := by
    rw [← sum_equivFin (S) g,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mass hn C L hc ht hT root rule z w P hw adj j]
    change (Column.J:ℝ) * (((C.fullPrescription T).links L hc ht).s (Fin.castAdd _ ((S).equivFin.symm j).val.1) - sp) *
      HeadTripod.lands (T:=T) C L hc ht root ((S).equivFin.symm j).val P.P = _
    unfold g
    ring
  have cD : cutSum (splitPoint x root) (Family.lift (M).w.val.val) = cutSum x P.P := by
    change cutSum (splitPoint x root) (Family.lift w.val.val) = _
    rw [hw,cutSum_splitPoint_lift root P.P hr]
  unfold PoolWallWith.budget3
  rw [fee,cD]
  unfold g
  ring

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.floor
#print axioms Reservations.Laminar.ChainWalls.price_exact
