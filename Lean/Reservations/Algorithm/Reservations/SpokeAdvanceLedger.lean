import Reservations.SpokeAdvanceClassFinal
import Reservations.SiteNextNet
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compare three physical completions with the same connectors. The
ordinary quotient reassignment covers every remaining spoke debit. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 3500000
set_option maxRecDepth 10500

namespace FinalRefund
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (Y : ℤ → Piece n → Labels n) (W : Realized L T)
local notation "δ" => Windows.clipped d
local notation "ℱ" => family J A hh hc hT

def feeBound := min (netDue J A hh hc hT W)
  (min (PriorityRefund.orderedCost J A hh hc hT W) (Quotient.reprice J A hh hT W hc))

theorem exact_le (v : Valid (ℱ) Y) :
    exactFee J A hh hc hT Y W v ≤ feeBound J A hh hc hT W :=
  le_min (net_fee J A hh hc hT W Y v)
    (le_min (le_sub_iff_add_le.mpr (PriorityRefund.actual J A hh hc hT Y W v))
      (Quotient.exact_reprice J A hh hT W hc Y v))

theorem fee_ordered : feeBound J A hh hc hT W ≤ PriorityRefund.orderedCost J A hh hc hT W :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem fee_repriced : feeBound J A hh hc hT W ≤ Quotient.reprice J A hh hT W hc :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem fee_paid : feeBound J A hh hc hT W ≤ W.bonus :=
  (fee_repriced J A hh hc hT W).trans (Quotient.reprice_bonus J A hh hT W hc)

def finalCount (T : Labels n) (j : ℤ) :=
  (Direct.destinations A hh j (high L h T j)).card - hitCount J A hh j

local notation "Δ" => PriorityRefund.finals J A hh hT W

theorem count (j : ℤ) :
    shortCount J A hh j ≤ finalCount J A hh T j + (Δ j).card := by
  have bound := PriorityRefund.destination_bound J A hh hT W j
  unfold finalCount shortCount
  omega

theorem fee_of_count {f : ℤ → ℕ}
    (size : ∀ j, shortCount J A hh j ≤ f j + (Δ j).card) :
    feeBound J A hh hc hT W ≤ ∑ j ∈ J, ceiling d j h * f j := by
  have disjoint : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Δ i) (Δ j) := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun e hi hj => ne (d.strict_price.injective ?_)
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2.2.1.symm.trans
      (mem_filter.mp (mem_sdiff.mp hj).1).2.2.1
  have sub : J.biUnion (Δ) ⊆ PriorityRefund.drops J A hh hT W := by
    intro e he
    obtain ⟨j,hj,mem⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨j,hj,(mem_inter.mp (PriorityRefund.final_sub J A hh hT W j mem)).1⟩
  have refund := sum_le_sum_of_subset_of_nonneg (f:=δ) sub
    (fun e _ _ => (hc.nonneg e).trans (d.adjusted_ge _))
  rw [sum_biUnion (fun i hi j hj ne => disjoint i hi j hj ne)] at refund
  refine (fee_ordered J A hh hc hT W).trans (sub_le_iff_le_add.mpr ((short_paid J A hh hc hT W).trans
    (le_trans ?_ (add_le_add le_rfl refund))))
  rw [←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have low := sum_le_sum (s:=Δ j) (fun e he =>
    ((mem_filter.mp (mem_sdiff.mp he).1).2.2.2).trans (d.adjusted_ge _))
  rw [sum_const,nsmul_eq_mul,mul_comm] at low
  have le : (shortCount J A hh j : ℝ) ≤ (f j : ℝ) + (Δ j).card := by
    exact_mod_cast size j
  have cost := mul_le_mul_of_nonneg_left le (window d j hh).pos.le
  rw [mul_add] at cost
  exact cost.trans (add_le_add le_rfl low)

theorem fee_count :
    feeBound J A hh hc hT W ≤ ∑ j ∈ J, ceiling d j h * finalCount J A hh T j :=
  fee_of_count J A hh hc hT W (count J A hh hT W)

theorem fee_premium {f : ℤ → ℕ}
    (size : ∀ j, ((A j).data hh).forest.card ≤ (Δ j).card + (A j).represented hh + f j) :
    feeBound J A hh hc hT W + unusedToll J A hh hc hT W ≤
      ∑ j ∈ J, Windows.floorPrice d j * h * f j :=
  (add_le_add (fee_ordered J A hh hc hT W) le_rfl).trans (PriorityRefund.premium J A hh hc hT W size)

/-- The remaining signed cost at an individual step. Each dropped
attachment contributes only the gap below the threshold. Each represented
step also returns its one reserved premium and the unspent site toll. -/
def localBill (i : Fin L.m) :=
  (∑ j ∈ J, PriorityRefund.debit J A hh hT W j i) -
  (if i ∈ used J A hh then unitAt L i * (h + Rows.toll L h i) - forfeited W i else 0)

theorem fee_local : feeBound J A hh hc hT W ≤ ∑ i, localBill J A hh hT W i := by
  have debit := PriorityRefund.ordered_debit J A hh hc hT W
  rw [unusedToll] at debit
  refine (fee_ordered J A hh hc hT W).trans ?_
  unfold localBill
  rw [sum_sub_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib]
  simp_rw [mul_add]
  rw [sum_add_distrib,←sum_mul]
  linarith only [debit,use_tolls J A hh hc hT]

end FinalRefund

section
open Grid Attachments Attachments.Connectors Ranked PriceIntervals
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {p : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}

theorem spoke_local (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (rx : RationalData x) (charge : ℝ) (J : Finset ℤ) (A : ∀ j, Board L j)
    {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204) :
    spokeCost W hc rx charge (FinalRefund.feeBound J A hh hc hT W) ≤
      charge + 2.70 * (Grid.floorPrice L hc +
        ∑ i, (FinalRefund.localBill J A hh hT W i - shareAt W i)) := by
  refine (min_le_right _ _).trans ?_
  rw [sum_sub_distrib]
  have eq : (∑ i, shareAt W i) = W.bonus := rfl
  linarith only [FinalRefund.fee_local J A hh hc hT W,eq]

theorem ledger_final_components (W : Realized L T) (rx : RationalData x)
    (H : (fundedRequests L p q t l w).Selection) (far : Fin L.m → ℝ)
    (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    {outstanding child : ℝ} {S : Finset (Fin L.m)} (covered : Covered W rx H far full S)
    {events : Finset ℝ} (P : Spokes.Partition events)
    (paid : ∀ z, ∀ hz : z ∈ P.cells,
      (∑ i ∈ Sᶜ, netBill rx H far W i) + outstanding - child +
      spokeCost W hc rx (charge rx full P)
        (FinalRefund.feeBound (levels L rx) (board L rx full) (legal P hz) hc hT W) ≤ 0) :
    Ledger W hc rx full hT ((∑ i, finalBill rx H far W i) + outstanding - child) := by
  refine ⟨events,P,fun z hz Y valid => ?_⟩
  rw [net_total]
  have spoke := spokeCost_mono W hc rx (charge rx full P)
    (FinalRefund.exact_le (levels L rx) (board L rx full) (legal P hz) hc hT Y W valid)
  linarith only [spoke,paid z hz,unpaid_le W rx H far full covered,
    uncovered_bound W rx H far full hc hT,factor_value W hc]

end
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.FinalRefund.fee_count
#print axioms Reservations.Assembly.Discount.Cutoff.ledger_final_components
