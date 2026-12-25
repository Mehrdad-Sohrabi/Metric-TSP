import Reservations.HeadT1Cells
import Reservations.HeadT1Weights
import Reservations.MemberBills
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Removed members, §8.8

At a small removed cell the paragraph following Eq. head:T1 allows
(2·154 − 1.5)D_g e. This fits G_gap even with the lower regional
price c_Q e/2. The actual site term is consequently memberBill,
including at medium sites.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open TSPGap RecursiveTSP Finset Classical Column Grid Bands.Schedules Assembly
open Exterior.Controls.Region (phiBill bill_nn)
set_option maxHeartbeats 3200000

def removedGap (k e : ℝ) :=
  if e ≤ (y0:ℝ) then 306.5*(gamma:ℝ)*rho*k*e else (gamma:ℝ)*rho*k*(2+e)

theorem removed_rate : 306.5*(gamma:ℝ)*rho - (cQ:ℝ)/2*chi*rho ≤ (Ggap:ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr
    (show 306.5*gamma*rho-cQ/2*chi*rho ≤ Ggap by decide +kernel)
  push_cast at h
  exact h

/-- The two cases I' < 3e and I' ≥ 3e in §8.8, after averaging. -/
theorem removed_small {k e : ℝ} (hk : 0 ≤ k) (he : 0 ≤ e) (hy : e ≤ (y0:ℝ)) :
    (gamma:ℝ)*rho*k*max (3*e) (2*Child.distribution e-1.5*e) ≤ removedGap k e := by
  rw [removedGap,ite_eq_left hy]
  have hh : max (3*e) (2*Child.distribution e-1.5*e) ≤ 306.5*e := by
    apply max_le
    · linarith only [he]
    have h : Child.distribution e ≤ 154*e := min_le_right _ _
    linarith only [h]
  have hn := mul_nonneg (mul_nonneg HeadPole.gamma_nn (by norm_num [rho] : 0 ≤ (rho:ℝ))) hk
  linarith only [mul_le_mul_of_nonneg_left hh hn]

theorem removed_member {e s a k : ℝ} (he : 0 ≤ e) (hk : 0 ≤ k)
    (h : s = (chi:ℝ)*a - (1-(chi:ℝ))*k) :
    s*((cQ:ℝ)*phiBill e) + removedGap k e ≤
      a*((cQ:ℝ)*chi*phiBill e) + (Ggap:ℝ)*k*e := by
  unfold removedGap
  split
  · rename_i hy
    rw [small_phi hy,h,show 1-(chi:ℝ) = (chi:ℝ)*rho by norm_num [chi,mu,rho]]
    linarith only [mul_le_mul_of_nonneg_right removed_rate (mul_nonneg hk he)]
  · rename_i h'
    have hs' : s ≤ (chi:ℝ)*a := h.trans_le (sub_le_self _ (mul_nonneg
      (show 0 ≤ 1-(chi:ℝ) by norm_num [chi,mu,rho]) hk))
    have hn : 0 ≤ (cQ:ℝ)*phiBill e := mul_nonneg (by norm_num [cQ]) (bill_nn he)
    linarith only [skipped_large (le_of_not_ge h') hk, mul_le_mul_of_nonneg_right hs' hn]

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (hc : IsMetric c) (L : d.Schedules hx)

def gapAt (U : Finset (Fin (n+1))) : ℝ :=
  if U ∈ L.removals then removedGap (skipped hc d.u U) (Grid.excess x U)
  else gapCharge (skipped hc d.u U) (Grid.excess x U)

def regionalAt (U : Finset (Fin (n+1))) : ℝ :=
  if U ∈ L.removals then (cQ:ℝ)*chi*phiBill (Grid.excess x U)
  else (chi:ℝ)*regional (Grid.excess x U)

theorem regional_sum :
    (∑ U ∈ members c, arrival hc d.u U * regionalAt L U) ≤
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U)) +
      atSites L (memberBill L) := by
  rw [← active_sum hc (shift_ok d) L.removals (regionalAt L)]
  apply add_le_add
  · refine sum_le_sum fun U hU => ?_
    obtain ⟨h,hn,ha⟩ := mem_filter.mp hU
    rw [regionalAt,ite_eq_right hn]
    exact mul_le_mul_of_nonneg_left (regional_exterior (Grid.excess_nn hx h)) ha.le
  · apply le_of_eq
    calc
      _ = ∑ U ∈ (members c) ∩ L.removals,
          arrival hc d.u U*((cQ:ℝ)*chi*phiBill (Grid.excess x U)) :=
        sum_congr rfl fun U hu => by rw [regionalAt,ite_eq_left (mem_inter.mp hu).2]
      _ = _ := by
        rw [L.sum_removed hc]
        unfold atSites memberBill
        exact sum_congr rfl fun i _ => by ring

theorem grid_memberBill :
    (cQ:ℝ)*(∑ R : d.Region, R.price*phiBill (Grid.excess x R.P)) +
      (∑ U ∈ members c, gapAt hc L U) ≤
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U)) +
        atSites L (memberBill L) + (Ggap:ℝ)*skippedExcess hc x d.u := by
  refine le_trans ?_ (add_le_add (regional_sum hc L) le_rfl)
  have hz : phiBill (Grid.excess x univ) = 0 := by
    rw [Grid.excess,ite_eq_left rfl,small_phi (by norm_num [y0])]
    norm_num
  have hb := sum_birth hc d (fun U => phiBill (Grid.excess x U)) hz
  rw [← hb,skippedExcess,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  obtain ⟨_,hs,hk,_⟩ := prices_nn hc (shift_ok d) hU
  rw [mul_left_comm (cQ:ℝ),← mul_assoc (Ggap:ℝ)]
  unfold gapAt regionalAt
  split
  · exact removed_member (Grid.excess_nn hx hU) hk (birth_price hc (shift_ok d) hU)
  exact gap_at_member (Grid.excess_nn hx hU) hs hk (birth_price hc (shift_ok d) hU)

end Reservations.Laminar.HeadT1
