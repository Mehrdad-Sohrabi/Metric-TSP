import Reservations.MixedHeadDeductions
import Reservations.HeadT1Removed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The available mixed regional price
At a remaining member use the full exterior term, transferred from
arrival price to birth price. At a removed member preserve the plain
site bill. Thus a change of tariff at one region affects only its
own bill and one regional credit.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Column Grid Bands.Schedules Assembly
open Exterior.Controls.Region (phiBill phiSmall_eq exterior_ge_bill bill_nn phiBill_at_zero)
open scoped Classical
set_option maxHeartbeats 3800000

def remainingPrice (e : ℝ) := (mu:ℝ) * Child.exterior e

theorem remaining_eq (e : ℝ) : (chi:ℝ)*remainingPrice e = Child.exterior e := by
  rw [remainingPrice,← mul_assoc,show (chi:ℝ)*mu = 1 by norm_num [chi,mu,rho],one_mul]

theorem remaining_low {e : ℝ} (hy : e ≤ (y:ℝ)) :
    remainingPrice e = (cStar:ℝ)*(phiBill e + if 0.24 < e then 0.0339*(2+e) else 0) := by
  rw [remainingPrice,Child.exterior,ite_eq_left hy,phiSmall_eq hy]
  have h : (chi:ℝ)*mu = 1 := by norm_num [chi,mu,rho]
  linear_combination
    (cStar:ℝ)*(phiBill e + if 0.24 < e then 0.0339*(2+e) else 0)*h

theorem remaining_ge {e : ℝ} (he : 0 ≤ e) : (cQ:ℝ)*phiBill e ≤ remainingPrice e := by
  apply le_of_mul_le_mul_left _ (show 0 < (chi:ℝ) by norm_num [chi,mu,rho])
  rw [remaining_eq,← mul_assoc]
  exact exterior_ge_bill he

theorem gap_remaining {e s a k : ℝ} (he : 0 ≤ e) (hk : 0 ≤ k)
    (h : s = (chi:ℝ)*a - (1-(chi:ℝ))*k) :
    s*remainingPrice e + gapCharge k e ≤ a*Child.exterior e + (Ggap:ℝ)*k*e := by
  rw [← remaining_eq]
  unfold gapCharge
  split
  · rename_i hy
    rw [remaining_low (hy.trans (by norm_num [y0,y])),small_phi hy,
      ite_eq_right (not_lt.mpr (hy.trans (by norm_num [y0])))]
    linarith only [mixed_reduction (phi_prices.1.trans phi_prices.2) hk he h]
  · rename_i hy
    have hs : s ≤ (chi:ℝ)*a := h.trans_le (sub_le_self _ (mul_nonneg
      (show 0 ≤ 1-(chi:ℝ) by norm_num [chi,mu,rho]) hk))
    have hn : 0 ≤ remainingPrice e :=
      (mul_nonneg (by norm_num [cQ]) (bill_nn he)).trans (remaining_ge he)
    linarith only [skipped_large (le_of_not_ge hy) hk,mul_le_mul_of_nonneg_right hs hn]

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (hc : IsMetric c) (L : d.Schedules hx)

def mixedRoom (U : Finset (Fin (n+1))) :=
  if U ∈ L.removals then (cQ:ℝ)*phiBill (Grid.excess x U) else remainingPrice (Grid.excess x U)

theorem mixedRoom_ge (P : d.Region) :
    (cQ:ℝ)*phiBill (Grid.excess x P.P) ≤ mixedRoom L P.P := by
  unfold mixedRoom
  split
  · exact le_rfl
  exact remaining_ge (HeadPole.parent_excess_nn P hx)

theorem mixedRoom_sum :
    (∑ U ∈ members c, arrival hc d.u U * ((chi:ℝ)*mixedRoom L U)) =
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U)) +
      atSites L (memberBill L) := by
  rw [← active_sum hc (shift_ok d) L.removals (fun U => (chi:ℝ)*mixedRoom L U)]
  congr 1
  · refine sum_congr rfl fun U hU => ?_
    rw [mixedRoom,ite_eq_right (mem_filter.mp hU).2.1,remaining_eq]
  calc
    _ = ∑ U ∈ (members c) ∩ L.removals,
        arrival hc d.u U*((cQ:ℝ)*chi*phiBill (Grid.excess x U)) := by
      refine sum_congr rfl fun U hu => ?_
      rw [mixedRoom,ite_eq_left (mem_inter.mp hu).2]
      ring
    _ = _ := by
      rw [L.sum_removed hc]
      unfold atSites memberBill
      exact sum_congr rfl fun i _ => by ring

theorem mixedRoom_grid :
    (∑ P : d.Region, P.price*mixedRoom L P.P) + (∑ U ∈ members c, gapAt hc L U) ≤
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U)) +
        atSites L (memberBill L) + (Ggap:ℝ)*skippedExcess hc x d.u := by
  have hz : mixedRoom L univ = 0 := by
    rw [mixedRoom,Grid.excess,ite_eq_left rfl,remaining_low (by norm_num [y]),phiBill_at_zero]
    split_ifs <;> norm_num at *
  rw [← mixedRoom_sum hc L,← sum_birth hc d (mixedRoom L) hz,skippedExcess,
    mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  obtain ⟨_,_,hk,_⟩ := prices_nn hc (shift_ok d) hU
  rw [← mul_assoc (Ggap:ℝ)]
  unfold gapAt mixedRoom
  split
  · rw [mul_left_comm (chi:ℝ),← mul_assoc (cQ:ℝ) (chi:ℝ)]
    exact removed_member (Grid.excess_nn hx hU) hk (birth_price hc (shift_ok d) hU)
  rw [remaining_eq]
  exact gap_remaining (Grid.excess_nn hx hU) hk (birth_price hc (shift_ok d) hU)

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.mixedRoom_grid
