import Reservations.HeadT1Price
import Reservations.HeadT1Joint
import Reservations.BirthBalance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Charging skipped prices to the grid in §8

At a small cell the nonmixed estimate may use c_Q φ e, even when the
nonmixed debit is smaller. The difference between the birth and arrival
prices then saves at least 1.23 χ per unit of skipped price. This is the
reduction needed to fit the printed G_gap.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Column Grid Bands.Schedules
open Exterior.Controls.Region (phiBill phiSmall_eq exterior_ge_bill bill_nn)
open scoped Classical
set_option maxHeartbeats 3800000

/-- Skipped-rate payment, in units before the final multiplication by t. -/
def gapCharge (k e : ℝ) : ℝ :=
  if e ≤ (y0:ℝ) then 2*(alpha:ℝ)*gamma*rho*k*e else (gamma:ℝ)*rho*k*(2+e)

/-- Regional debit used in §8.8 for the nonmixed choice. -/
def regional (e : ℝ) : ℝ :=
  if e ≤ (y0:ℝ) then (cQ:ℝ)*phi*e else (cQ:ℝ)*phiBill e

theorem phi_prices :
    1.23 ≤ (cQ:ℝ)*phi ∧ (cQ:ℝ)*phi ≤ (cStar:ℝ)/2 := by
  constructor
  · norm_num [cQ,phi]
  · have h := (Rat.cast_le (K := ℝ)).mpr (show cQ*phi ≤ cStar/2 by decide +kernel)
    push_cast at h
    exact h

theorem small_phi {e : ℝ} (h : e ≤ (y0:ℝ)) : phiBill e = e/2 := by
  have hy : e ≤ (y:ℝ) := h.trans (by norm_num [y0,y])
  rw [← phiSmall_eq hy,Child.phiSmall,ite_eq_left (h.trans (by norm_num [y0])),
    min_eq_left h]
  ring

theorem regional_ge {e : ℝ} (he : 0 ≤ e) : (cQ:ℝ)*phiBill e ≤ regional e := by
  unfold regional
  split
  · rename_i h
    rw [small_phi h]
    norm_num [cQ,phi]
    linarith only [he]
  exact le_rfl

theorem regional_exterior {e : ℝ} (he : 0 ≤ e) :
    (chi:ℝ)*regional e ≤ Child.exterior e := by
  unfold regional
  split
  · rename_i h
    have hy : e ≤ (y:ℝ) := h.trans (by norm_num [y0,y])
    have hp : ¬0.24 < e := not_lt.mpr (h.trans (by norm_num [y0]))
    rw [Child.exterior,ite_eq_left hy,phiSmall_eq hy,small_phi h,ite_eq_right hp]
    have hn : 0 ≤ (chi:ℝ) := by norm_num [chi,mu,rho]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right phi_prices.2 he) hn]
  rw [← mul_assoc]
  exact exterior_ge_bill he

theorem regional_site {e : ℝ} (he : 0 ≤ e) :
    (chi:ℝ)*regional e ≤ (cQ:ℝ)*chi*(e+min e 2) := by
  unfold regional
  split
  · rename_i h
    rw [min_eq_left (h.trans (by norm_num [y0]))]
    norm_num [chi,mu,rho,cQ,phi]
    linarith only [he]
  have hn : 0 ≤ (cQ:ℝ)*chi := by norm_num [cQ,chi,mu,rho]
  linarith only [mul_le_mul_of_nonneg_left (phiBill_le_double he) hn]

theorem gap_at_member {e s a k : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (hk : 0 ≤ k)
    (h : s = (chi:ℝ)*a - (1-(chi:ℝ))*k) :
    s*((cQ:ℝ)*phiBill e) + gapCharge k e ≤ a*((chi:ℝ)*regional e) + (Ggap:ℝ)*k*e := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (regional_ge he) hs) le_rfl).trans ?_
  unfold regional gapCharge
  split
  · linarith only [mixed_reduction phi_prices.1 hk he h]
  · rename_i h'
    have hs' : s ≤ (chi:ℝ)*a := h.trans_le (sub_le_self _ (mul_nonneg
      (show 0 ≤ 1-(chi:ℝ) by norm_num [chi,mu,rho]) hk))
    have hn : 0 ≤ (cQ:ℝ)*phiBill e := mul_nonneg (by norm_num [cQ]) (bill_nn he)
    linarith only [skipped_large (le_of_not_ge h') hk, mul_le_mul_of_nonneg_right hs' hn]

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (hc : IsMetric c) (L : d.Schedules hx)

def gaps (hc : IsMetric c) (x : Vec (n+1)) (s : ℝ) :=
  ∑ U ∈ members c, gapCharge (skipped hc s U) (Grid.excess x U)

theorem grid_gap (d : Bands c x) (hx : x ∈ subtourLP (n+1)) :
    (cQ:ℝ)*(∑ R : d.Region, R.price*phiBill (Grid.excess x R.P)) + gaps hc x d.u ≤
      (∑ U ∈ members c, arrival hc d.u U * ((chi:ℝ)*regional (Grid.excess x U))) +
      (Ggap:ℝ)*skippedExcess hc x d.u := by
  have hz : phiBill (Grid.excess x univ) = 0 := by
    rw [Grid.excess,ite_eq_left rfl,small_phi (by norm_num [y0])]
    norm_num
  have hb := sum_birth hc d (fun U => phiBill (Grid.excess x U)) hz
  rw [← hb,gaps,skippedExcess,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  obtain ⟨_,hs,hk,_⟩ := prices_nn hc (shift_ok d) hU
  rw [mul_left_comm (cQ:ℝ),← mul_assoc (Ggap:ℝ)]
  exact gap_at_member (Grid.excess_nn hx hU) hs hk (birth_price hc (shift_ok d) hU)

end Reservations.Laminar.HeadT1
