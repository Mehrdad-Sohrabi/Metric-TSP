import Reservations.SiteNextPrunePrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The remaining spoke cost after the final Kruskal deletions
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open Bands.Region.Step Bands.Residual
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  {D E : Finset (Piece n)} {e : Label n} {i : Fin L.m} {V : Piece n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (W : Realized L T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT

def recovered (T : Labels n) :=
  ∑ e ∈ T.filter (redundant J A h), Windows.clipped d e

def netDue := due J A hh hc hT W - recovered (h:=h) J A T

theorem omitted_sum (T : Labels n) :
    (∑ e ∈ allDrops J A h T, Windows.clipped d e) =
      (∑ e ∈ omittedLinks J A h T, Windows.clipped d e) + recovered (h:=h) J A T := by
  have eq : allDrops J A h T = omittedLinks J A h T ∪ T.filter (redundant J A h) := by
    ext e
    simp only [allDrops,omittedLinks,omitEdge,mem_filter,mem_union,and_or_left]
  rw [eq]
  apply sum_union
  refine disjoint_left.mpr fun e he hf => ?_
  obtain ⟨i,bad⟩ := (mem_filter.mp he).2
  have := bad.1
  have := (mem_filter.mp hf).2.1
  omega

include hc in
theorem recovered_nn : 0 ≤ recovered (h:=h) J A T :=
  sum_nonneg fun e _ => (hc.nonneg e).trans (d.adjusted_ge _)

theorem netDue_le : netDue J A hh hc hT W ≤ due J A hh hc hT W :=
  sub_le_self _ (recovered_nn J A hc)

theorem netDue_short : netDue J A hh hc hT W ≤ shortfall J A hh - recovered (h:=h) J A T :=
  sub_le_sub (short_paid J A hh hc hT W) le_rfl

theorem net_fee (Y : ℤ → Piece n → Labels n) (v : Valid (ℱ) Y) :
    exactFee J A hh hc hT Y W v ≤ netDue J A hh hc hT W := by
  have less := reduced_price J A hh hc hT Y W v
  rw [omitted_sum J A T] at less
  rw [netDue,←balance]
  linarith only [less]

theorem net_zero (high : shortfall J A hh ≤ recovered (h:=h) J A T) :
    netDue J A hh hc hT W ≤ 0 :=
  (netDue_short J A hh hc hT W).trans (sub_nonpos.mpr high)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.net_fee
#print axioms Reservations.Assembly.Discount.Cutoff.net_zero
