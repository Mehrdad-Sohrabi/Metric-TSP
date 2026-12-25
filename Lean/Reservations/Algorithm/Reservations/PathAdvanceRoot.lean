import Reservations.SoftTodayGain

/-!
# §6.7. Retaining the unspent part of the root charge

The pressure argument uses `topAllowance` once. In the final price
estimate the root term is potentially much larger. For every region,
`price_root` gives a factor of 27.59, whereas the unique top region
uses only factor 2. This difference pays a total of 393 exceptional
leaf charges, each priced as high as the most expensive region.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Schedules
variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)

/-- The portion of the price allowance still available after the pressure
and articulation calculations. -/
def rootReserve (hc : IsMetric c) (r : Fin n) :=
  L.smallSupport + wi*(2*rootCharge hc d r - topAllowance d)

def priceCeiling (hc : IsMetric c) (d : Bands c x) (r : Fin n) :=
  2*rootCharge hc d r / 27.59

theorem ceiling_nonneg (hc : IsMetric c) (d : Bands c x) (r : Fin n) :
    0 ≤ priceCeiling hc d r := by
  have h : 0 ≤ topAllowance d :=
    sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le (topExtra_nn R)
  exact div_nonneg (h.trans (top_correction hc d r)) (by norm_num)

theorem region_le_ceiling (hc : IsMetric c) (r : Fin n) (R : d.Region) :
    R.price ≤ priceCeiling hc d r := by
  rw [priceCeiling,le_div_iff₀ (by norm_num : (0:ℝ) < 27.59)]
  unfold rootCharge
  linarith only [price_root hc d r R]

theorem top_le_ceiling (hc : IsMetric c) (d : Bands c x) (r : Fin n) :
    topAllowance d ≤ 2*priceCeiling hc d r := by
  by_cases hp : ∃ R : d.Region, R.P = univ
  · obtain ⟨R,hR⟩ := hp
    rw [topAllowance,sum_eq_single_of_mem R (mem_univ _),topExtra,ite_eq_left hR,mul_comm]
    · exact mul_le_mul_of_nonneg_left (region_le_ceiling hc r R) (by norm_num)
    intro S _ hne
    have hs : S.P ≠ univ := fun h => hne (Region.P_injective (h.trans hR.symm))
    simp [topExtra,hs]
  have no (R : d.Region) : R.P ≠ univ := fun h => hp ⟨R,h⟩
  simp only [topAllowance,topExtra,ite_eq_right (no _),mul_zero,sum_const_zero]
  exact mul_nonneg (by norm_num) (ceiling_nonneg hc d r)

theorem reserve_amount (hc : IsMetric c) (r : Fin n) :
    7.507*priceCeiling hc d r ≤ L.rootReserve hc r := by
  have hw : 0 ≤ wi := weight_limits.1.trans weight_limits.2.1
  have coeff : (7.507:ℝ) ≤ wi*(27.59-2) := by
    norm_num [wi,Paths.Price.wi,Column.k,Column.f,Column.sig]
  refine le_trans (mul_le_mul_of_nonneg_right coeff (ceiling_nonneg hc d r)) ?_
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw)
    (le_add_of_nonneg_left L.smallSupport_nn : _ ≤ L.rootReserve hc r)
  have h := top_le_ceiling hc d r
  have scale : 27.59*priceCeiling hc d r = 2*rootCharge hc d r := by
    rw [priceCeiling,mul_div_cancel₀ _ (by norm_num : (27.59:ℝ) ≠ 0)]
  linarith only [h,scale]

theorem reserve_393 (hc : IsMetric c) (r : Fin n) :
    0.019071*393*priceCeiling hc d r ≤ L.rootReserve hc r :=
  le_trans (mul_le_mul_of_nonneg_right (by norm_num) (ceiling_nonneg hc d r))
    (L.reserve_amount hc r)

theorem pressure_at_top :
    (∑ R, R.price * ∑ J ∈ (L.localPlan R).cyclic,
      ((L.localPlan R).pressureCredit J + (L.localPlan R).bridgeCreditAt J)) +
      L.smallSupport ≤ L.childE + wi*(L.HO + topAllowance d) + L.articulationDraw := by
  rw [smallSupport,childE,HO,sumFinal,sumFinal,sumFinal,topAllowance,articulationDraw,
    ← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [← mul_add,← mul_add (R.price),mul_left_comm wi,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left ((L.localPlan R).regional_and_bridges hx)
    (d.positive R.level).le

end Bands.Schedules

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

theorem afterBridges_with_reserve (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) :
    a.afterLocal + L.rootReserve hc r ≤
      a.afterBridges + freeLocal hc L r + a.premiums/(Column.v:ℝ) := by
  have h := sum_le_sum (s := univ) fun R _ => mul_le_mul_of_nonneg_left
    ((P.search R).actual_local (a.dirs R) (a.pairs.earlier R) hx (full R) (a.funded R))
    (show 0 ≤ R.price from (d.positive R.level).le)
  have hh := L.pressure_at_top
  simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] at h hh
  unfold afterLocal afterBridges premiums PriceFamily.XP Schedules.rootReserve freeLocal
  linarith only [h,hh]

namespace Tracking
variable {a} (t : a.Tracking)

theorem priced_of_reserve (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy)
    (paid : a.afterBridges ≤ L.rootReserve hc r) : t.priced hc r := by
  have h₁ : a.afterLocal ≤ freeLocal hc L r + a.premiums/(Column.v:ℝ) :=
    by linarith only [a.afterBridges_with_reserve hc r full,paid]
  have h₂ := mul_le_mul_of_nonneg_left h₁ v_pos.le
  rw [mul_add,mul_div_cancel₀ _ v_pos.ne'] at h₂
  unfold priced
  linarith only [h₂,t.afterSoft_bound h,t.total_soft_paid hc full h]

end Tracking
end Grid.PriceFamily.Played
end Reservations
#print axioms Reservations.Bands.Schedules.reserve_393
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.priced_of_reserve
