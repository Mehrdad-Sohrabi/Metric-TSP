import Reservations.PathExposurePrice

/-! # Recovering the full terminal count from exposure witnesses -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

theorem witness_total : q.exposedTotal ≤
    ∑ s ∈ q.steps, ∑ U ∈ q.witnesses s, q.exposedFee U := by
  unfold witnesses
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun U _ => ?_
  have hh (t : Step n) (_ : t ∈ q.steps) :
      0 ≤ if q.ExposureAt t U then q.exposedFee U else 0 :=
    ite_nonneg (q.exposedFee_nn U) le_rfl
  by_cases h : q.isolatedByRemoval U
  · obtain ⟨s,hs,he⟩ := q.witness_found h
    exact (ite_eq_left he).symm.trans_le (single_le_sum hh hs)
  exact (show q.exposedFee U = 0 from ite_eq_right h).trans_le (sum_nonneg hh)

theorem exposedFee_one (hx : x ∈ subtourLP n) (hu : U ∈ q.final) : q.exposedFee U ≤ 1 := by
  rw [exposedFee]
  split
  · exact max_le zero_le_one (sub_le_self _ (q.loss_nn hx hu))
  exact zero_le_one

theorem secondary_price (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    (∑ U ∈ q.witnesses s \ s.C, q.exposedFee U) ≤ s.increase R := by
  have hc := q.secondary_count hs
  refine le_trans ?_ (Nat.cast_le.mpr hc)
  rw [← mul_one ((q.witnesses s \ s.C).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun U hu => ?_
  exact q.exposedFee_one hx (q.witnesses_mem.mp (mem_sdiff.mp hu).1).inFinal

theorem exposure_price (hx : x ∈ subtourLP n) : q.exposedTotal ≤ q.frontierCost + q.creation := by
  unfold frontierCost creation
  rw [← sum_add_distrib]
  refine q.witness_total.trans (sum_le_sum fun s hs => ?_)
  rw [← sum_inter_add_sum_sdiff _ s.C]
  exact add_le_add (q.principal_price hx hs) (q.secondary_price hx hs)

theorem frontier_high (hx : x ∈ subtourLP n) :
    q.frontierCost + q.finalHigh ≤ R.twice := by
  linarith only [q.high_total hx,show q.frontierCost ≤ ∑ s ∈ q.steps, high R s from
    sum_le_sum fun _ hs => q.frontier_le hx hs]

theorem rank_price (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.terminalRank + q.QC + q.creation ≤ q.D + q.frontierCost + q.incidental := by
  linarith only [q.rank_incidence hx hq,q.exposure_price hx]

end Reservations.Bands.Region.Schedule
