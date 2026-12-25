import Reservations.SiteParentCases
import Reservations.SiteRootReduced
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The scalar price at every surviving region
The smaller correction saved on untested regions pays the active
root arrivals. The large-excess allowance is needed only above four.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Column Grid Bands HeadPole HeadT1
open scoped Classical
set_option maxHeartbeats 4300000
set_option maxRecDepth 5400

theorem local_floor {e : ℝ} (h : 0 ≤ e) :
    -(rho:ℝ) ≤ Child.localTerm (Child.coeff e) e := by
  have hr : 0 ≤ (rho:ℝ) := by norm_num [rho]
  rw [Child.localTerm]
  split
  · have hh := div_nonneg hr (le_max_of_le_right h : 0 ≤ max (Column.g:ℝ) e)
    linarith only [mul_nonneg h (add_nonneg zero_le_two hh),mul_le_mul_of_nonneg_left (F_le e) hr]
  rename_i hl
  have hs := parent_nn h
  rw [parentRate,ite_eq_right hl] at hs
  have hh : max 0 (2-e) ≤ 2 := max_le zero_le_two (by linarith only [h])
  linarith only [h,hs,hh,show 2/1272 ≤ (rho:ℝ) by norm_num [rho]]

theorem root_scalar {e : ℝ} (he : 0 ≤ e) :
    (gamma:ℝ)*(2*e-Child.localTerm (Child.coeff e) e) ≤
    (cQ:ℝ)+(if 4 < e then (gamma:ℝ)*(e/2-1) else 0) := by
  have hq : 0 ≤ (cQ:ℝ) := by norm_num [cQ]
  rcases le_or_gt e 2 with h|h
  · have hq' : (gamma:ℝ)*(4+rho) ≤ cQ := by
      exact_mod_cast (by decide +kernel : gamma*(4+rho) ≤ cQ)
    rw [ite_eq_right (show ¬ 4 < e by linarith only [h]),add_zero]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [h,local_floor he]) gamma_nn) hq'
  have hy : (y0:ℝ) < e := lt_trans (by norm_num [y0]) h
  have hh := parent_high (show 0.4 ≤ e by linarith only [h])
  have hm : max 0 (2-e) = 0 := max_eq_left (by linarith only [h])
  rw [parentRate,ite_eq_right hy.not_ge,Child.localRebate,
    ite_eq_right (show ¬ e ≤ 1 by linarith only [h]),hm] at hh
  rw [Child.localTerm,ite_eq_right hy.not_ge]
  split
  · rename_i he'
    linarith only [hq,mul_le_mul_of_nonneg_left
      (show 2*e-Child.loss (Child.coeff e) e ≤ e/2-1 by linarith only [hh]) gamma_nn]
  rename_i he'
  exact (mul_nonpos_of_nonneg_of_nonpos gamma_nn (by linarith only [he',hh])).trans
    (by linarith only [hq])

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (hc : IsMetric c) (L : d.Schedules hx)
local notation "𝕣" => Fin.last n

def rateAt (U : Piece (n+1)) : ℝ :=
  if 𝕣 ∈ U ∨ U ∈ L.removals then 0 else headCoeff * parentRate (Grid.excess x U)

theorem sum_rate :
    (∑ P : d.Region, P.price * rateAt L P.P) =
    ∑ U ∈ Grid.active hc d.u L.removals, birth hc d.u U * rateAt L U := by
  rw [← sum_birth hc d (rateAt L) (by simp [rateAt])]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro U hU hu
  have h := prices_nn hc (shift_ok d) hU
  by_cases hm : U ∈ L.removals
  · simp [rateAt,hm]
  have h' : arrival hc d.u U ≤ 0 := le_of_not_gt fun ha => hu (mem_filter.mpr ⟨hU,hm,ha⟩)
  rw [le_antisymm (h.2.2.2.trans h') h.2.1,zero_mul]

def activeRoot (U : Piece (n+1)) : ℝ :=
  (cQ:ℝ)/2*rootFee 𝕣 U + rootTail x 𝕣 U

theorem sum_activeRoot :
    (∑ U ∈ Grid.active hc d.u L.removals, arrival hc d.u U * activeRoot (x:=x) U)
      ≤ activeGift hc L := by
  have hq : 0 ≤ (cQ:ℝ)/2 := by norm_num [cQ]
  simp only [activeRoot,mul_add,sum_add_distrib,activeGift,Grid.bill]
  refine add_le_add ?_ le_rfl
  simp_rw [mul_left_comm (arrival hc d.u _) ((cQ:ℝ)/2),← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (root_fee_total (d := d) hc 𝕣)) hq
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun U hU _ => ?_
  refine mul_nonneg (prices_nn hc (shift_ok d) hU).1 ?_
  unfold rootFee
  split <;> norm_num

end Reservations.Laminar.HeadSite

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed HeadPole
open Laminar.HeadSite
set_option maxHeartbeats 4200000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n

theorem rate_charge {U : Piece (n+1)} (hu : U ∈ Grid.active hc (𝔇).u (𝕃).removals) :
    birth hc (𝔇).u U * rateAt 𝕃 U ≤ ownRoom (x:=x) (s:=s) (hs:=hs) hc U +
      arrival hc (𝔇).u U * activeRoot (x:=x) U := by
  obtain ⟨hU,hm,hp⟩ := mem_filter.mp hu
  have he := Grid.excess_nn hx hU
  have hn := (member_info hU).2
  by_cases hr : 𝕣 ∈ U
  · simp only [rateAt,hr,true_or,ite_true,mul_zero,ownRoom,activeRoot,
      rootFee,ite_eq_left hn,rootTail,true_and]
    rw [← mul_add]
    refine mul_nonneg hp.le ?_
    linarith only [root_scalar he]
  simp only [rateAt,hr,hm,or_self,ite_false,ownRoom,activeRoot,rootFee,false_and,
    rootTail,mul_zero,add_zero]
  exact parent_price he (prices_nn hc (shift_ok 𝔇) hU).2.2.1 (birth_price hc (shift_ok 𝔇) hU)

theorem rate_sum :
    (∑ P : (𝔇).Region, P.price * rateAt 𝕃 P.P) ≤
      (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals,
        ownRoom (x:=x) (s:=s) (hs:=hs) hc U) + activeGift hc 𝕃 := by
  rw [sum_rate]
  refine le_trans ?_ (add_le_add le_rfl (sum_activeRoot hc 𝕃))
  rw [← sum_add_distrib]
  exact sum_le_sum fun U hU => rate_charge (s:=s) (hs:=hs) hc hx hU

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.rate_sum
