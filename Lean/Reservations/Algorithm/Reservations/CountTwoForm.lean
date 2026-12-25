import Reservations.CountTwoEntry

/-!
# Matrix bounds for the two-success event
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Count
open Finset MatrixLaw PanelChart
open MatrixCorner (u u_sum u_nonneg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem len_two (r : ℝ) (z : Fin 8 → ℝ) (hz1 : ∑ i,z i = 1) :
    let t := u z 3 + u z 4
    ∑ j, u z j * len r twoOut j = t*(r^2/2)+(1-t)*(r^3/3) := by
  intro t
  have hu := (u_sum z).trans hz1
  have h j : len r twoOut j =
      (succ twoOut j:ℝ)*(r^2/2)+(1-(succ twoOut j:ℝ))*(r^3/3) := by
    rw [len,show cnt twoOut = 2 by rfl]
    have H := succ_le_one twoOut j
    interval_cases he : succ twoOut j <;> norm_num [Single.lengthCharge]
  have hh : (∑ j, u z j * (succ twoOut j:ℝ)) = t := by
    norm_num [two_active,Fin.sum_univ_eight,t]
  simp_rw [h]
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,mul_sub,mul_one,sum_sub_distrib,hu,hh]

def baseCost (v : Knot) (M : ℝ) := v.b * rate M + v.r^3/3
def twoCost (v : Knot) (M : ℝ) :=
  if 2.60 ≤ M then baseCost v M + 0.062 else v.b/4 + v.r^2/2

theorem compare_cost {v : Knot} (hv : Mean.Safe v) (M : ℝ) :
    baseCost v M ≤ twoCost v M := by
  have hr := hv.2.1
  unfold twoCost
  split
  · linarith
  · next h =>
    rw [baseCost,rate,ite_eq_right h]
    linarith only [hv.1.1,mul_le_mul_of_nonneg_right hr.2 (sq_nonneg v.r),sq_nonneg v.r]

theorem two_form {v : Knot} (hv : Mean.Safe v) (ha : v.a ≤ 1) (M : ℝ)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) :
    bilinear z (physical v M twoOut) ≤ twoCost v M := by
  let r := if v.ramp then 0 else v.r
  let t := u z 3 + u z 4
  let Q := ∑ j, ∑ k, u z j * chg r 0.20 (1/30) M v.a twoOut j k * u z k
  have hr : 0 ≤ v.r ∧ v.r ≤ 1 := ⟨hv.2.1.1,by linarith only [hv.2.1.2]⟩
  have hr' : 0 ≤ r ∧ r ≤ 1 := by unfold r;split; exacts [⟨le_rfl,zero_le_one⟩,hr]
  have hu := (u_sum z).trans hz1
  have he : bilinear z (physical v M twoOut) =
      v.b*Q + ∑ j, u z j * len v.r twoOut j := by
    simp only [physical_eq,form_split,zero_mul,zero_add,hu,one_mul]
    unfold Q r
    ring
  rw [he,twoCost]
  split
  · next h =>
    have hq : Q ≤ 0.22-0.02*t := two_pair hr' ⟨hv.2.2.1,ha⟩ h z hz hz1
    have hu₀ := u_nonneg hz
    have ht₀ : 0 ≤ t := add_nonneg (hu₀ 3) (hu₀ 4)
    have ht₁ : t ≤ 1 := by
      simp only [Fin.sum_univ_eight] at hu
      unfold t
      linarith only [hu,hu₀ 0,hu₀ 1,hu₀ 2,hu₀ 5,hu₀ 6,hu₀ 7]
    have hs : v.r^2/2 ≤ 0.02 := by linarith only [pow_le_pow_left₀ hv.2.1.1 hv.2.1.2 2]
    have hlen : (∑ j, u z j * len v.r twoOut j) = t*(v.r^2/2)+(1-t)*(v.r^3/3) :=
      len_two v.r z hz1
    rw [hlen,baseCost,rate,ite_eq_left h]
    have hr₀ := hr.1
    linarith only [mul_le_mul_of_nonneg_left hq hv.1.1,mul_le_mul_of_nonneg_left hs ht₀,
      mul_nonneg (sub_nonneg.mpr hv.1.2) (sub_nonneg.mpr ht₁),hv.1.2,
      mul_nonneg ht₀ (pow_nonneg hr₀ 3)]
  · have hq : Q ≤ 1/4 := by
      have h := chg_form_le (r:=r) (M:=M) (R:=0.20) (c:=1/30)
        (by norm_num) (by norm_num) hv.2.2.1 twoOut hz
      simpa only [show cnt twoOut = 2 by rfl,show lam 2 = 1/4 by norm_num [lam],hz1,
        one_pow,mul_one] using h
    have hl : ∑ j, u z j * len v.r twoOut j ≤ v.r^2/2 := by
      refine le_trans (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (len_le_star hr twoOut j) (u_nonneg hz j)) ?_
      rw [← sum_mul,hu,show cnt twoOut = 2 by rfl]
      norm_num [lenStar,Single.lengthCharge]
    linarith only [mul_le_mul_of_nonneg_left hq hv.1.1,hl]

end Reservations.Exterior.CertKernel.Count
