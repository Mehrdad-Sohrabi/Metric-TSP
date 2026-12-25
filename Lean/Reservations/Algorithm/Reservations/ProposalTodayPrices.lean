import Reservations.ProposalTodaySideI
import Reservations.ProposalTodaySideY
import Reservations.ProposalTodayAllRows
import Reservations.Low

/-!
# Full head prices in §8

Each row is valid over its entire excess interval from zero to the
tabulated upper endpoint. No additional restriction on the width or
the reserved fraction is needed beyond the original chart domain.
-/
noncomputable section

namespace Reservations.Exterior.Proposals.Small.Survivor
open Column
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
variable {e u T : ℝ}

theorem full_prices {z : Sites.HeadRow} (h : z ∈ Sites.headRows)
    (hn : 0 ≤ e) (hr : e ≤ (z.hi:ℝ))
    (hu : e < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-e) :
    1 ≤ (z.K:ℝ) * min (factorI e u T) (factorY e u T) := by
  obtain ⟨hq,he,d,hd,A⟩ := all_bounds h hn hr
  rw [mul_min_of_nonneg _ _ hq.le]
  exact le_min (A.sideI hd hn he hu hi ht hl) (A.sideY hn he hu hi ht hl)

theorem row_prices {r q : ℚ} (h : (r,q) ∈ headData)
    (hn : 0 ≤ e) (hr : e ≤ (r:ℝ))
    (hu : e < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-e) :
    1 ≤ (q:ℝ) * min (factorI e u T) (factorY e u T) := by
  obtain ⟨z,hz,rfl,rfl⟩ := surviving_member h
  exact full_prices hz hn hr hu hi ht hl

theorem ordinary_price {j : ℚ} (hj : 0 ≤ j) (h : j < 0.24)
    (hu : (j:ℝ) < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-j) :
    (Sites.Low.coeff j:ℝ) ≤ (K:ℝ) * min (factorI j u T) (factorY j u T) := by
  obtain ⟨z,hz,_,_,hr,hit⟩ :=
    Sites.Low.lookupHit Sites.headRows 0 j Sites.Low.complete hj h
  have h₀ := (Rat.cast_nonneg (K:=ℝ)).mpr hj
  have h₁ := (Rat.cast_lt (K:=ℝ)).mpr hr
  have hh := full_prices hz h₀ h₁.le hu hi ht hl
  have hq := (all_bounds hz h₀ h₁.le).1
  have hk : 0 ≤ (K:ℝ) := by norm_num [K]
  have eq : Sites.Low.coeff j = K / z.K := by rw [Sites.Low.coeff,hit]; rfl
  rw [eq,Rat.cast_div,div_le_iff₀ hq]
  linarith only [mul_le_mul_of_nonneg_left hh hk]

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.row_prices
#print axioms Reservations.Exterior.Proposals.Small.Survivor.ordinary_price
