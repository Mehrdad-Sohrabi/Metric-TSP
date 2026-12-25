import Reservations.UltraPass

/-!
# Certified lower bound over a real box from the packed Bernstein tests

The new copositivity test works on the numerator before any division.
Its correction already includes the safety margin multiplied by the
class denominator. The original Bernstein interpolation then applies.
-/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 20000

theorem class_bound (sound : RawSound) (B : IntBox) (ok : B.Valid)
    (t : PackEM) (rep : Represents t B.e) (pass : passAll B t = true)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i)
    {I T A : ℕ} (hI : I ≤ 2) (hT : T ≤ 4) (hA : A ≤ 2) :
    (4 * 100 ^ 5 * (B.margin : ℝ)) * csz I T A * (∑ i, z i)^2 ≤
      ∑ a, ∑ b, z a * z b * clsR B.reals (B.entry a b) I T A := by
  have h1 := pass_at B t pass hI hT hA
  dsimp only [passOne] at h1
  have hp := sound (correction_covers B t rep hI hT hA) h1 z hz
  simp only [qform,B.numerator ok _ _ hI hT hA,B.denominator hI hT hA] at hp
  let r := (B.margin : ℝ) * (4 * 100 ^ 5 * csz I T A)
  have he : (∑ a, ∑ b, z a * z b * r) = (4 * 100 ^ 5 * (B.margin : ℝ)) *
      csz I T A * (∑ i, z i)^2 := by
    simp only [← sum_mul,← mul_sum]
    unfold r
    ring
  simp only [mul_sub,sum_sub_distrib] at hp
  exact he.symm.trans_le (sub_nonneg.mp hp)

theorem box_bound (sound : RawSound) (B : IntBox) (ok : B.Valid)
    (t : PackEM) (rep : Represents t B.e) (pass : passAll B t = true)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i)
    {d x α : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1) (ha : 0 ≤ α ∧ α ≤ 1) :
    (B.margin : ℝ) / 10 ^ 8 * (∑ i, z i)^2 ≤ B.realForm z d x α := by
  have he : (B.margin : ℝ) / 10 ^ 8 =
      (4 * 100 ^ 5 * (B.margin : ℝ)) / (4 * 100 ^ 5 * 10 ^ 8) := by ring
  rw [he]
  exact form_box_ge B.reals B.entry z _ hd hx ha fun _ _ _ hi hj hk =>
    class_bound sound B ok t rep pass z hz (by omega) (by omega) (by omega)

/-- Each passing packed trial certifies the whole continuous box. -/
theorem trial_sound (sound : RawSound)
    {V A lo hi dl dh : ℕ} {low : Bool} {H0 H1 e1 e2 pmin : ℕ} {e : EM} {t : PackEM}
    (rep : Represents t e)
    (hA : A ≤ 100000000) (hlo : lo ≤ 200) (hhi : hi ≤ 200)
    (hdl : dl ≤ 100) (hdh : dh ≤ 100)
    (pass : trial V A lo hi dl dh low H0 H1 e1 e2 pmin t = true)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i)
    {d t α : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (ha : 0 ≤ α ∧ α ≤ 1) :
    let B := IntBox.ofInputs V A lo hi dl dh low H0 H1 e1 e2 pmin e
    (B.margin : ℝ) / 10 ^ 8 * (∑ i, z i)^2 ≤ B.realForm z d t α := by
  intro B
  rw [← pass_eq (e := e)] at pass
  exact box_bound sound B (IntBox.valid_inputs hA hlo hhi hdl hdh) _ rep pass z hz hd ht ha

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.trial_sound
