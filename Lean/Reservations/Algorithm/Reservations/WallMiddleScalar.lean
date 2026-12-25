import Reservations.ProposalTodayMiddle
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Laminar.HeadTripod.Middle
set_option maxHeartbeats 5000000
set_option maxRecDepth 8500

/- §8. Expand as nonnegative Bernstein monomials on the indicated
boxes. For slope bounds the polynomial is a divided difference. -/

def K (e : ℝ) := 0.303 * 0.990 * 3.41040 * (1-e/2)^2
def J (e : ℝ) := 0.0335 * 0.990 * 3.41040 * (1-e/2) * (1-e)
def U (e : ℝ) := (1-e)/2
def V (e : ℝ) := 1-1.5*e
def D (e : ℝ) := 0.5-e+0.009+0.05*(e-0.282)
def S (e : ℝ) := K e * U e * V e
def priceI (e t : ℝ) := t + K e * (U e-t) * (1-1.5*t) * (1-2*t)
def priceY (e t z : ℝ) := t + K e * (1-1.5*(t-z)) * (V e-z) * (U e-t+z) * (1-z/0.79)
def plus (e t z : ℝ) :=
  t + K e * (1-1.5*(t-z)) * (U e-t+z) * ((V e-z)*(1-z/0.836) + z*(0.5-t-e)) +
    J e * (U e-t+z) * (0.5-t-e) * (1-z/0.836)
def P (z : ℝ) := plus 0.282 z z - D 0.282 + 0.009
def upper (e : ℝ) := 4.8*(0.29*(e-0.283)*1.66-0.13*(e-0.31))

theorem caseI_left {e t : ℝ}
    (he : 0.282 ≤ e) (heu : e ≤ 0.4)
    (ht : 0 ≤ t) (htu : t ≤ 0.1135) :
    0 ≤ priceI e t - D e - 0.0051 := by
  have he₀ := sub_nonneg.mpr he
  have he₁ := sub_nonneg.mpr heu
  have ht₁ := sub_nonneg.mpr htu
  rw [show priceI e t - D e - 0.0051 =
      ((0.4-e)^3 * ((0.1135-t)^3 * 38896647955446952000000 +
        (0.1135-t)^2 * t * 36859312254498526318000 +
        (0.1135-t) * t^2 * 1537093295313039501206 +
        t^3 * 263283156578341959347) +
      (0.4-e)^2 * (e-0.282) * ((0.1135-t)^3 * 147026342620743200000000 +
        (0.1135-t)^2 * t * 245837119615651135800000 +
        (0.1135-t) * t^2 * 176285159311934827437600 +
        t^3 * 67995793702613853212141) +
      (0.4-e) * (e-0.282)^2 * ((0.1135-t)^3 * 184759197111040000000000 +
        (0.1135-t)^2 * t * 399943239995492160000000 +
        (0.1135-t) * t^2 * 363909959100887800320000 +
        t^3 * 139686555968024740158400) +
      (e-0.282)^3 * ((0.1135-t)^3 * 76419396096000000000000 +
        (0.1135-t)^2 * t * 190418578332544000000000 +
        (0.1135-t) * t^2 * 188690383602334208000000 +
        t^3 * 71819283892109223040000)) / 2402335209457000000 by
    unfold priceI D K U
    ring]
  positivity

theorem caseI_right {e t : ℝ}
    (he : 0.282 ≤ e) (heu : e ≤ 0.4)
    (ht : 0.1135 ≤ t) (htu : t ≤ 0.227) :
    0 ≤ priceI e t - D e - 0.0051 := by
  have he₀ := sub_nonneg.mpr he
  have he₁ := sub_nonneg.mpr heu
  have ht₀ := sub_nonneg.mpr ht
  have ht₁ := sub_nonneg.mpr htu
  rw [show priceI e t - D e - 0.0051 =
      ((0.4-e)^3 * ((0.227-t)^3 * 263283156578341959347 +
        (0.227-t)^2 * (t-0.1135) * 42605644157012254876 +
        (0.227-t) * (t-0.1135)^2 * 33870336952186471825340 +
        (t-0.1135)^3 * 30779868624924678305952) +
      (0.4-e)^2 * (e-0.282) * ((0.227-t)^3 * 67995793702613853212141 +
        (0.227-t)^2 * (t-0.1135) * 231689602903748291835246 +
        (0.227-t) * (t-0.1135)^2 * 356646006799278064595292 +
        (t-0.1135)^3 * 183473608983730587546728) +
      (0.4-e) * (e-0.282)^2 * ((0.227-t)^3 * 139686555968024740158400 +
        (0.227-t)^2 * (t-0.1135) * 474209376707260640630400 +
        (0.227-t) * (t-0.1135)^2 * 620542075208237840620800 +
        (t-0.1135)^3 * 276979894220591039987200) +
      (e-0.282)^3 * ((0.227-t)^3 * 71819283892109223040000 +
        (0.227-t)^2 * (t-0.1135) * 242225319750321130240000 +
        (0.227-t) * (t-0.1135)^2 * 297488450628517844480000 +
        (t-0.1135)^3 * 124210497296624952320000)) / 2402335209457000000 by
    unfold priceI D K U
    ring]
  positivity

theorem spare {e : ℝ}
    (he : 0.282 ≤ e) (heu : e ≤ 0.4) :
    0 ≤ S e - D e + 0.08 := by
  have he₀ := sub_nonneg.mpr he
  have he₁ := sub_nonneg.mpr heu
  rw [show S e - D e + 0.08 =
      ((0.4-e)^4 * 1170633233786611413 +
      (0.4-e)^3 * (e-0.282) * 6802032359293450900 +
      (0.4-e)^2 * (e-0.282)^2 * 15724786722670920000 +
      (0.4-e) * (e-0.282)^3 * 15547208798976000000 +
      (e-0.282)^4 * 5458469804800000000) / 24234722000000000 by
    unfold S D K U V
    ring]
  positivity

theorem caseY_upper {e : ℝ}
    (he : 0.312 ≤ e) (heu : e ≤ 0.4) :
    0 ≤ S e + upper e - D e - 0.00062 := by
  have he₀ := sub_nonneg.mpr he
  have he₁ := sub_nonneg.mpr heu
  rw [show S e + upper e - D e - 0.00062 =
      ((0.4-e)^4 * 3284104428778 +
      (0.4-e)^3 * (e-0.312) * 82033488477422525 +
      (0.4-e)^2 * (e-0.312)^2 * 250877481409732500 +
      (0.4-e) * (e-0.312)^3 * 255385604836000000 +
      (e-0.312)^4 * 86543944550000000) / 29282000000000 by
    unfold S upper D K U V
    ring]
  positivity

theorem slope_lo {t z : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ 0.17)
    (hz : 0 ≤ z) (hzu : z ≤ 0.17) (order : t ≤ z) :
    0 ≤ P z - P t - 0.56*(z-t) := by
  have ht₁ := sub_nonneg.mpr htu
  have hz₁ := sub_nonneg.mpr hzu
  have diff := sub_nonneg.mpr order
  rw [show P z - P t - 0.56*(z-t) =
      (z-t) * ((0.17-t) * ((0.17-z) * 11241962344881642074 +
          z * 28021514357282626139) +
        t * ((0.17-z) * 28021514357282626139 +
          z * 44801066369683610204)) / 34318750000000000000 by
    unfold P plus D K J U V
    ring]
  positivity

theorem slope_hi {t z : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ 0.17)
    (hz : 0 ≤ z) (hzu : z ≤ 0.17) (order : t ≤ z) :
    0 ≤ 0.61*(z-t) - (P z-P t) := by
  have ht₁ := sub_nonneg.mpr htu
  have hz₁ := sub_nonneg.mpr hzu
  have diff := sub_nonneg.mpr order
  rw [show 0.61*(z-t) - (P z-P t) =
      (z-t) * ((0.17-t) * ((0.17-z) * 48133037655118357926 +
          z * 31353485642717373861) +
        t * ((0.17-z) * 31353485642717373861 +
          z * 14573933630316389796)) / 34318750000000000000 by
    unfold P plus D K J U V
    ring]
  positivity

end Reservations.Laminar.HeadTripod.Middle
#print axioms Reservations.Laminar.HeadTripod.Middle.slope_hi
