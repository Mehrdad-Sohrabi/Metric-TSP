import Reservations.SitePairChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Interpolation at the mate direction in the first upper row (§12) -/
namespace Reservations.Sites
set_option maxHeartbeats 2600000

def cappedCoeff (j : ℚ) : ℚ :=
  if j < 0.06 then 1 else if j < 0.08 then 0.95 else if j < 0.10 then 0.87 else
    if j < 0.14 then 0.69 else 0

theorem cappedCoeff_bounds (j : ℚ) : 0 ≤ cappedCoeff j ∧ cappedCoeff j ≤ 1 := by
  rw [cappedCoeff]
  split_ifs <;> norm_num

theorem capped_linear {j : ℚ} (hj : 0 ≤ j) (hz : ℚ) :
    capped hz ≤ T*j + cappedCoeff j*(hz-r*j) := by
  have hr : 0 ≤ r := by decide +kernel
  have ht : r ≤ T := by decide +kernel
  have h := mul_le_mul_of_nonneg_right ht hj
  have hx (u : ℚ) (hu : u ≤ j) := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)
  have he (u : ℚ) (hu : u ≤ j) := mul_nonneg hr (sub_nonneg.mpr hu)
  have c0 : capped hz ≤ 0.14*T := min_le_left ..
  have c1 := (min_le_right (0.14*T) (min hz (min (T*0.06 + 0.95*(hz-r*0.06))
    (min (T*0.08 + 0.87*(hz-r*0.08)) (T*0.10 + 0.69*(hz-r*0.10))))))
  have c2 : capped hz ≤ hz := c1.trans (min_le_left ..)
  have c3 := c1.trans (min_le_right ..)
  have c4 : capped hz ≤ T*0.06 + 0.95*(hz-r*0.06) := c3.trans (min_le_left ..)
  have c5 := c3.trans (min_le_right ..)
  have c6 : capped hz ≤ T*0.08 + 0.87*(hz-r*0.08) := c5.trans (min_le_left ..)
  have c7 : capped hz ≤ T*0.10 + 0.69*(hz-r*0.10) := c5.trans (min_le_right ..)
  rw [cappedCoeff]
  split
  · linarith only [h,c2]
  next h₁ =>
    split
    · linarith only [c4,hx _ (not_lt.mp h₁),he _ (not_lt.mp h₁)]
    next h₂ =>
      split
      · linarith only [c6,hx _ (not_lt.mp h₂),he _ (not_lt.mp h₂)]
      next h₃ =>
        split
        · linarith only [c7,hx _ (not_lt.mp h₃),he _ (not_lt.mp h₃)]
        next h₄ =>
          linarith only [c0,mul_le_mul_of_nonneg_left (not_lt.mp h₄) (hr.trans ht)]

theorem capped_support {j : ℚ} (hj : 0 ≤ j) (H : ℚ) :
    capped (γ*H/2) ≤ T*j + γ/2*(φ*j + cappedCoeff j*max 0 (H-(3+φ)*j)) := by
  obtain ⟨h0,h1⟩ := cappedCoeff_bounds j
  have he := mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) (H-(3+φ)*j)) h0
  have hb := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by decide +kernel : 0 ≤ φ) hj)
  have ht : cappedCoeff j*(H-3*j) ≤ φ*j+cappedCoeff j*max 0 (H-(3+φ)*j) :=
    by linarith only [he,hb]
  have hh := capped_linear hj (γ*H/2)
  rw [r] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht (by decide +kernel : 0 ≤ γ)]

end Reservations.Sites

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

theorem mate_shift {j a H p u m s f : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : p ≤ u) (hl : H-s ≤ m) (hh : m ≤ H)
    (hf : f ≤ (Sites.T:ℝ)*j + (gamma:ℝ)/2*Column.phi*j + activeGain a j (u+H)) :
    f - (Sites.T:ℝ)*j - (gamma:ℝ)*(u-p)/2 + (gamma:ℝ)*H/2 ≤
      (gamma:ℝ)*m/2 + (gamma:ℝ)*s + (gamma:ℝ)/2*Column.phi*j + activeGain a j (p+m) := by
  have hs := gain_shift (e := j) ha ha' (add_le_add hp hh)
  linarith only [hf,hs,mul_le_mul_of_nonneg_left hl gamma_nn]

theorem full_mate {j H : ℚ} {p m s : ℝ} (hj : 0 ≤ j) (hy : j ≤ Sites.y)
    (hp : p ≤ (Sites.U:ℝ)) (hl : (H:ℝ)-s ≤ m) (hh : m ≤ (H:ℝ)) :
    (Sites.Fh Sites.T (Sites.U+H):ℝ) - (Sites.T:ℝ)*j - (gamma:ℝ)*((Sites.U:ℝ)-p)/2 +
      (gamma:ℝ)*H/2 ≤ (gamma:ℝ)*m/2 + (gamma:ℝ)*s + (gamma:ℝ)/2*Column.phi*j +
        activeGain (Sites.Low.coeff j) j (p+m) := by
  obtain ⟨_,hw⟩ := Sites.Low.witness Sites.f j le_rfl (by decide +kernel) hj hy
  refine mate_shift (by exact_mod_cast hw.fullLo) (by exact_mod_cast hw.fullHi) hp hl hh ?_
  have hb := Grid.sc_le (Sites.head_support Sites.T (Sites.U+H) (by decide +kernel) hj hy)
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_zero,Rat.cast_max,
    show ((2:ℚ):ℝ) = 2 by norm_num,show ((3:ℚ):ℝ) = 3 by norm_num,
    show Sites.φ = Column.phi from rfl,show Sites.γ = Column.gamma from rfl] at hb
  unfold activeGain
  linarith only [hb]

theorem capped_mate {j H : ℚ} {m s : ℝ} (hj : 0 ≤ j)
    (hl : (H:ℝ)-s ≤ m) (hh : m ≤ (H:ℝ)) :
    (Sites.capped (gamma*H/2):ℝ) - (Sites.T:ℝ)*j + (gamma:ℝ)*H/2 ≤
      (gamma:ℝ)*m/2 + (gamma:ℝ)*s + (gamma:ℝ)/2*Column.phi*j +
        activeGain (Sites.cappedCoeff j) j m := by
  obtain ⟨h0,h1⟩ := Sites.cappedCoeff_bounds j
  have ha : 0 ≤ (Sites.cappedCoeff j:ℝ) := by exact_mod_cast h0
  have ha' : (Sites.cappedCoeff j:ℝ) ≤ 1 := by exact_mod_cast h1
  have hb := Grid.sc_le (Sites.capped_support hj H)
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_zero,Rat.cast_max,
    show ((2:ℚ):ℝ) = 2 by norm_num,show ((3:ℚ):ℝ) = 3 by norm_num,
    show Sites.φ = Column.phi from rfl,show Sites.γ = Column.gamma from rfl] at hb
  have ht := mate_shift (j := (j:ℝ)) (f := (Sites.capped (gamma*H/2):ℝ)) ha ha'
    (le_refl (0:ℝ)) hl hh (by rw [zero_add,activeGain]; linarith only [hb])
  simpa only [zero_add,sub_self,mul_zero,zero_div,sub_zero] using ht

end Reservations.Assembly
