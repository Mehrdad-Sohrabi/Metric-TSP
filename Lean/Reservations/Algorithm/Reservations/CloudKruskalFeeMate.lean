import Reservations.CloudKruskalFeeRoom
import Reservations.CloudAcyclicSpoke
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Include the restoration allowance on active primary spokes.
It is disjoint from the secondary component fee. -/
noncomputable section
namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules PriceIntervals
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx) (rx : RationalData x)

theorem total_with_mate_fees (full : ∀ R, (L.localPlan R).Full) (positive : ∀ i, 0 < (L.trial i).x) :
    (∑ i ∈ activeSpokes L rx, item L rx i) + (∑ i, (spokeFee L rx i + mateSpoke L rx i)) ≤
      ∑ j ∈ levels L rx, ∑ i ∈ (contacts L rx j).sites,
        Spokes.s7 L (D.s j) (highLargeInc L) i := by
  have eq : (∑ i ∈ activeSpokes L rx, (spokeFee L rx i + mateSpoke L rx i)) = ∑ i, (spokeFee L rx i + mateSpoke L rx i) := by
    refine sum_subset (subset_univ _) (fun i _ hi => ?_)
    rw [spokeFee,ite_eq_right (fun h => hi h.1),mateSpoke,ite_eq_right (fun h => hi h.1),add_zero]
  rw [← eq, ← sum_add_distrib, ← levels_sum L rx (fun i => item L rx i + (spokeFee L rx i + mateSpoke L rx i))]
  refine sum_le_sum fun j _ => sum_le_sum fun i hi => ?_
  obtain ⟨h,hj⟩ := mem_filter.mp (show i ∈ atLevel L rx j from hi)
  obtain ⟨hs,hz,_,pos⟩ := (mem_filter.mp h).2
  have p : D.s j = L.price i := by rw [← hj];rfl
  rw [p,spokeFee]
  by_cases hc : bothTouched L i
  · rw [ite_eq_left ⟨h,hc⟩,item,mateSpoke,ite_eq_right
      (fun z => zero_ne_one (z.2.symm.trans hc.2.1)),add_zero]
    linarith only [selected_line_fee L rx i hs (full _) hz pos (positive i) hc]
  rw [ite_eq_right (fun z => hc z.2),zero_add]
  by_cases hp : (L.step i).increase (L.site i) = 0
  · exact selected_line_mate L rx i hs (full _) hz pos h hp
  rw [mateSpoke,ite_eq_right (fun z => hp z.2),add_zero]
  exact selected_line L rx i hs (full _) hz pos

namespace Cutoff
open Spokes
variable {L} {T : Labels (n+1)} (W : Realized L T)
theorem earnings_with_mate_fees (rat : RationalData x) (full : ∀ R, (L.localPlan R).Full)
    (positive : ∀ i, 0 < (L.trial i).x) :
    earnings rat W + (∑ i, (spokeFee L rat i + mateSpoke L rat i)) ≤
      Live.margin (levels L rat) (board L rat full) W (fun _ => highLargeInc L) := by
  rw [earnings,sum_sub_distrib,← levels_sum L rat (Grid.spendable W),sub_add_eq_add_sub]
  exact sub_le_sub (total_with_mate_fees L rat full positive) le_rfl
end Cutoff
end Reservations.Assembly.Discount

namespace Reservations.Manuscript.Sparse.Shore
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Early
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)}
  (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)

include full hT in
theorem focused_mate_fee_tour {pay : Fin L.m → ℝ} (pr : Prices W pay) (positive : ∀ i, 0 < (L.trial i).x)
    (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) :
    let g := Grid.metricData hn hc hx unit ht
    TourAt c (3/2 + g.D d.u - (Grid.baseline W (g.H d.u)).full -
      (Grid.floorPrice L hc + (earnings rx W + (∑ i, (Discount.spokeFee L rx i + Discount.mateSpoke L rx i)) -
        (18.55 * (priceSlack W - L.joint hc - Shore.credit L pay) + Reservations.Directed.childRoom hc L))/2.70)) := by
  intro g
  let A := board L rx full
  have bound := Live.tour_with_price (Discount.levels L rx) A W hc hT (fun _ => highLargeInc L)
    (fun _ i => Discount.weights_sum L i) (fun P => Shore.integral A P hT hc pr) hn unit ht
  have paid : Live.reserve (Discount.levels L rx) A ≤ Reservations.Directed.childRoom hc L :=
    vertices_paid hc rx
  apply bound.mono
  exact sub_le_sub le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (earnings_with_mate_fees W rx full positive) (add_le_add le_rfl paid)) (by norm_num)))


end Reservations.Manuscript.Sparse.Shore

namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 370000
set_option maxRecDepth 10800

section Quotes
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T K : Labels (n+1)}
    (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
    (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
    (hn : 2 ≤ n) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)

set_option maxHeartbeats 3000000 in
include full hT in
theorem room_with_mate_fees {pay : Fin L.m → ℝ} (pr : Prices W pay) (positive : ∀ i, 0 < (L.trial i).x) {saving : ℝ}
    (shift : let g := metricData (by omega) hc hx unit ht
      0 ≤ shiftRoom (g.H d.u) (g.D d.u) (g.residual d.u))
    (low : uniform < tourOpt c)
    (external : L.mixedScore (HeadT1.bestSplit L) + saving/(extCost:ℝ) + (Column.precision:ℝ) ≤
        3/2-tourOpt c + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x d.u) :
    (∑ i, (Discount.spokeFee L rx i + Discount.mateSpoke L rx i)) ≤ extraRoom W hc rx hn unit ht saving + 18.55 * (Early.Concentration.credit L - Shore.credit L pay) := by
  let g := metricData (by omega) hc hx unit ht
  have pos : 0 < (extCost:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) < extCost)
  have h : saving ≤ exteriorCredit L uniform := by
    rw [exteriorCredit,←div_le_iff₀ pos,exteriorBase]
    linarith only [external,low]
  have hscore : totalScore W hc (g.H d.u) ≤ 3/2+g.D d.u-uniform := by
    linarith only [total_score_le W (by omega) hc unit ht,low]
  have connector : (baseline W (g.H d.u)).full + (priceSlack W + W.bonus + tourRoom W) ≤
      3/2+g.D d.u-uniform := (tourRoom_eq W hc hT hn unit ht).le.trans (sub_le_sub_left low.le _)
  have spokes := tourOpt_le hc (focused_mate_fee_tour W hc rx full hT pr positive (by omega) unit ht)
  have room := shared_after_spokes W hc (g.H d.u) (g.D d.u) uniform
    (offer:=tourRoom W) (earnings:=earnings rx W + (∑ i, (Discount.spokeFee L rx i + Discount.mateSpoke L rx i)) + 18.55 * Shore.credit L pay)
    (child:=Reservations.Directed.childRoom hc L) hscore connector
  have paid := room (by
    rw [show earnings rx W + (∑ i, (Discount.spokeFee L rx i + Discount.mateSpoke L rx i)) + 18.55 * Shore.credit L pay -
        (18.55 * (priceSlack W - L.joint hc) + Reservations.Directed.childRoom hc L) =
      earnings rx W + (∑ i, (Discount.spokeFee L rx i + Discount.mateSpoke L rx i)) - (18.55 * (priceSlack W - L.joint hc - Shore.credit L pay) +
        Reservations.Directed.childRoom hc L) by ring]
    linarith only [spokes,low])
  unfold extraRoom postSpokeRoom
  dsimp only at shift ⊢
  dsimp only [g] at paid
  linarith only [shift,h,paid]

end Quotes
end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.room_with_mate_fees

