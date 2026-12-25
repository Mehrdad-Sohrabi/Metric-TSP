import Reservations.CloudCycleArithmetic
import Reservations.CloudCycleStops
import Reservations.CloudAcyclicMain
import Reservations.CloudDiscount
import Reservations.CloudEndBonusCycle
import Reservations.CloudLayerCycles

/-!
# Simultaneous circuit restrictions

Use the best of the original comparison and three different incidence
weights, on the same trace assignment. A main terminal uses one less
referral in the degree count and two less in the incidence count.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} {U : Piece n}

theorem off_end_height (hx : x ∈ subtourLP n) (hq : q.Full) (b : q.BranchForest H T J) :
    q.endHeight J ≤ (∑ W ∈ (q.marked J \ q.isolates J) ∩ q.tracePool J, q.height J W) +
      0.584*(((q.circuit J).liveStrings H).card:ℝ) := by
  let I := q.marked J \ q.isolates J
  have sub : I \ q.tracePool J ⊆ q.activeEnds J := by
    intro U hu
    obtain ⟨hu,no⟩ := mem_sdiff.mp hu
    have ht := q.mark_terminal_base J (mem_sdiff.mp hu).1
    refine mem_inter.mpr ⟨?_,ht⟩
    by_contra hn
    exact no (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1,hn⟩,(mem_sdiff.mp hu).2⟩)
  have count : ((I \ q.tracePool J).card:ℝ) ≤ 2*(((q.circuit J).liveStrings H).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((q.circuit J).live_two b.rel b.first)
  have bound := sum_le_sum (s:=I \ q.tracePool J) (fun W _ =>
    (q.height_range hx hq b.rel.1 W).2.trans (by norm_num [Column.ell] : (Column.ell:ℝ) ≤ 0.292))
  rw [sum_const,nsmul_eq_mul] at bound
  have h := sum_inter_add_sum_sdiff I (q.tracePool J) (q.height J)
  unfold endHeight
  unfold I at count bound h
  linarith only [h,bound,count]

namespace PriceRun
open Step Residual Route Paths.Search
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

def mainCount (J) := (q.mainTerminals (B.heavy J) (q.portion P.tree J) J).card

def blockStop (J) := stopExcess (q.heavyClasses (B.heavy J) J).card
    (q.cycles J) (P.mainCount J) (liveCount B J)

def blockGain (_ : PriceRun S B) (J) := pressureGain (q.cycles J) (liveCount B J) (chargedCount B J)

theorem baseline_trace (C : N.TracePlan) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : S.Ordinary) (hsat : A.Saturated) :
    P.localGap A G J - q.offCycleExtra J +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.320752*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      B.completionCap J + q.directBudget J + C.offReserve + C.unusedTurns +
      (∑ U ∈ q.isolates J, unitVa x U) ≤
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J +
      0.116013*((P.discounted J).card:ℝ) + N.stopPrice := by
  have free : N.outsideLoss ≤ N.freeLoss :=
    sum_le_sum_of_subset_of_nonneg (show N.outsideFree ⊆ N.free from sdiff_subset)
      (fun _ hu _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp (mem_sdiff.mp hu).1).2))
  have hard : 0 ≤ (q.circuit J).insideLoss :=
    sum_nonneg fun _ hu => q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  rw [offCycleExtra,BranchBatch.stopPrice]
  linarith only [P.precise_discount_ledger A G N hx hq hs hsat,
    C.off_rates hx hq,q.tracePool_sum N.path.rel,mul_nonneg qe_nonneg hard,
    mul_le_mul_of_nonneg_left free tariff_values.2.1]

theorem mixed_cycle_net (C : N.TracePlan) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : S.Ordinary) (hsat : A.Saturated) (ht : 3 ≤ (q.terminals J).card) :
    P.localGap A G J - q.offCycleExtra J + P.blockGain J +
      0.61961*(q.spare (B.heavy J) J:ℝ) +
      0.239972*((q.heavyClasses (B.heavy J) J).card:ℝ) +
      B.completionCap J + q.directBudget J + C.offReserve + C.unusedTurns +
      (∑ U ∈ q.isolates J, unitVa x U) ≤
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J +
      0.259072 + 0.116013*((P.discounted J).card:ℝ) + P.blockStop J := by
  have stop : N.stopPrice ≤ 0.54039*(q.spare (B.heavy J) J:ℝ) +
      1.08078*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.0191 + P.blockStop J := by
    have h := N.stop_count (q.circuit J)
    rw [blockStop,mainCount,stopExcess,liveCount]
    linarith only [h]
  rw [blockGain,pressureGain,add_max,add_max,add_max]
  have rates : qE ≤ (Paths.Price.w₀:ℝ) ∧ 0.262 ≤ 2*qE ∧
      qE*(2*(Column.f:ℝ)) ≤ 0.044 := by
    norm_num [Paths.Price.w₀,Column.k,Column.f,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
      Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
      Column.theta,Column.R]
  have nn := add_nonneg (Nat.cast_nonneg (α:=ℝ) (liveCount B J))
    (Nat.cast_nonneg (α:=ℝ) (q.cycles J))
  have hp : 2*(q.cycles J:ℝ) - (2*(Column.f:ℝ))*((liveCount B J:ℝ)+(q.cycles J:ℝ)) ≤
      (q.circuit J).pressure := (q.circuit J).live_pressure N.path.rel N.path.first
  have first := P.baseline_trace A G N C hx hq hs hsat
  have low := P.shifted_trace_net A G N C hx hq hsat ht HeavyDirections.middleRate
    (rates.1.trans weight_limits.2.1)
  rw [liveCredit,max_eq_right (sub_nonpos.mpr rates.1),zero_mul,sub_zero] at low
  have middle := P.shifted_trace_net A G N C hx hq hsat ht high_circuit_rate.1
    (high_circuit_rate.2.1.trans weight_limits.2.1)
  rw [liveCredit,max_eq_right (sub_nonpos.mpr high_circuit_rate.2.1),zero_mul,sub_zero] at middle
  have large := P.shifted_trace_net A G N C hx hq hsat ht HeavyDirections.heavyRate le_rfl
  rw [liveCredit,max_eq_left (sub_nonneg.mpr weight_limits.2.1)] at large
  simp only [max_add]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · linarith only [first,stop]
  · linarith only [low,stop,mul_le_mul_of_nonneg_left hp qe_nonneg,
      mul_le_mul_of_nonneg_right rates.2.1 (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
      mul_le_mul_of_nonneg_right rates.2.2 nn]
  · linarith only [middle,stop,mul_le_mul_of_nonneg_left hp high_circuit_rate.1.weight_nn,
      mul_le_mul_of_nonneg_right high_circuit_rate.2.2 nn]
  linarith only [large,stop,P.live_rate hx hq N.path.rel]

theorem effective_end (C : N.TracePlan) (hx : x ∈ subtourLP n) (hq : q.Full)
    (ht : 3 ≤ (q.twoTerminals J).card) :
    0.065*q.endHeight J ≤ C.offReserve + C.unusedTurns +
      (∑ W ∈ q.isolates J, C.rescuedFee W) + 0.03796*(liveCount B J:ℝ) := by
  unfold liveCount
  linarith only [C.off_high_end_bonus hx hq ht,off_end_height hx hq N.path]

include N in
theorem sparse_cycle_test (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (ht : 3 ≤ (q.twoTerminals J).card)
    (sparse : (q.marked J).card + 2 ≤ (q.terminals J).card) :
    P.localGap A G J - q.offCycleExtra J + P.blockGain J +
      0.31461*(q.spare (B.heavy J) J:ℝ) +
      0.239972*((q.heavyClasses (B.heavy J) J).card:ℝ) +
      0.09165*((q.isolates J ∩ q.marked J).card:ℝ) ≤
    0.259072 + 0.116013*((P.discounted J).card:ℝ) + P.blockStop J +
      0.06862*((q.marked J \ q.isolates J).card:ℝ) +
      0.03796*(liveCount B J:ℝ) ∧
    P.localGap A G J - q.offCycleExtra J + P.blockGain J +
      0.22416*(q.spare (B.heavy J) J:ℝ) +
      0.123922*((q.heavyClasses (B.heavy J) J).card:ℝ) +
      0.07938*((q.isolates J ∩ q.marked J).card:ℝ) ≤
    0.259072 + P.blockStop J + 0.07737*(q.cycles J:ℝ) +
      0.042632*((q.marked J \ q.isolates J).card:ℝ) +
      0.03796*(liveCount B J:ℝ) := by
  obtain ⟨C⟩ := N.has_trace
  have jt := N.path.rel
  have many := ht.trans (card_le_card (show q.twoTerminals J ⊆ q.terminals J from sdiff_subset))
  have net := P.mixed_cycle_net A G N C hx hq hs hsat many
  have first := C.rebate_end_forest hx hq sparse
  have second := P.discount_forest C hx hq hs sparse
  rw [sum_add_distrib] at first second
  have bonus := P.effective_end N C hx hq ht
  have iso : 0 ≤ ∑ U ∈ q.isolates J, unitVa x U :=
    sum_nonneg fun _ hu => q.unitVa_nn_at hx
      (q.blocks.sub _ (mem_filter.mp jt.1).1 (mem_sdiff.mp (mem_filter.mp hu).1).1)
  constructor
  · linarith only [first,net,bonus,iso,isolate_height hx hq jt,end_height_cap hx hq jt]
  linarith only [second,net,bonus,iso,end_height_cap hx hq jt]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.sparse_cycle_test
