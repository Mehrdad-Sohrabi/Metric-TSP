import Reservations.MeanMix
import Reservations.CertPath

/-!
# Affine rates of the ordered trials

All three success probabilities are affine on one interpolation segment.
The same motion of the two ordered trials that preserves the price
breakpoints also bounds the sum of their absolute slopes by 0.01.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mean
open Set PanelChart
set_option maxHeartbeats 900000

theorem aff_range {t x y : ℝ} (ht : t ∈ I) (h : y ≤ x) :
    y ≤ affL t x y ∧ affL t x y ≤ x := by
  unfold affL
  constructor <;> nlinarith [ht.1,ht.2]

theorem width_line {t x y : ℝ} (ht : t ∈ I) (h : OneCell y x) :
    min (affL t x y) (200-affL t x y) = affL t (min x (200-x)) (min y (200-y)) := by
  obtain ⟨hl,hu⟩ := aff_range ht h.order
  rcases h.cut 100 with h₁|h₁ <;> norm_num at h₁
  · rw [min_eq_left (by linarith : affL t x y ≤ 200-affL t x y),
      min_eq_left (by linarith : x ≤ 200-x),min_eq_left (by linarith : y ≤ 200-y)]
  · rw [min_eq_right (by linarith : 200-affL t x y ≤ affL t x y),
      min_eq_right (by linarith : 200-x ≤ x),min_eq_right (by linarith : 200-y ≤ y)]
    unfold affL
    ring

def second (x y a : ℝ) (t : ℝ) := trialHi a (affL t x y)
def third (x y a : ℝ) (t : ℝ) := trialLo a (affL t x y)

theorem hi_aff {t x y a : ℝ} (ht : t ∈ I) (h : OneCell y x) :
    second x y a t = affL t (trialHi a x) (trialHi a y) := by
  unfold second trialHi
  rw [width_line ht h]
  unfold affL
  ring

theorem lo_aff {t x y a : ℝ} (ht : t ∈ I) (h : OneCell y x) :
    third x y a t = affL t (trialLo a x) (trialLo a y) := by
  unfold third trialLo
  rw [width_line ht h]
  unfold affL
  ring

theorem ordered_rates {a x y : ℝ} (h : OneCell y x) (hx : x ≤ 200)
    (hy : 0 ≤ y) (ha : 0 ≤ a ∧ a ≤ 1) :
    ∃ b c, Trial (second x y a) b ∧ Trial (third x y a) c ∧ b+c ≤ 0.01 := by
  have hxy := h.order
  have hb : trialHi a y ≤ trialHi a x ∧ trialLo a y ≤ trialLo a x := by
    unfold trialHi trialLo
    rcases h.cut 100 with h₁|h₁ <;> norm_num at h₁
    · rw [min_eq_left (by linarith : y ≤ 200-y),min_eq_left (by linarith : x ≤ 200-x)]
      constructor <;> nlinarith [ha.1,ha.2]
    · rw [min_eq_right (by linarith : 200-y ≤ y),min_eq_right (by linarith : 200-x ≤ x)]
      constructor <;> nlinarith [ha.1,ha.2]
  refine ⟨trialHi a x-trialHi a y,trialLo a x-trialLo a y,⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro t ht
    rw [hi_aff ht h]
    simp [second,affL]
  · simpa [second,affL] using (abs_of_nonpos (sub_nonpos.mpr hb.1)).trans_le
      (show -(trialHi a y-trialHi a x) ≤ _ from le_of_eq (neg_sub _ _))
  · intro t ht
    obtain ⟨hl,hu⟩ := aff_range ht hxy
    obtain ⟨h₀,h₁,h₂⟩ := ordered_trial ha (hy.trans hl) (hu.trans hx)
    exact ⟨h₀.trans h₁,h₂⟩
  · intro t ht
    rw [lo_aff ht h]
    simp [third,affL]
  · simpa [third,affL] using (abs_of_nonpos (sub_nonpos.mpr hb.2)).trans_le
      (show -(trialLo a y-trialLo a x) ≤ _ from le_of_eq (neg_sub _ _))
  · intro t ht
    obtain ⟨hl,hu⟩ := aff_range ht hxy
    obtain ⟨h₀,h₁,h₂⟩ := ordered_trial ha (hy.trans hl) (hu.trans hx)
    exact ⟨h₀,h₁.trans h₂⟩
  · linarith only [trialSum a x,trialSum a y,h.width]

theorem bin_rate {q : LawData} {u : ℝ} {s : ℕ}
    (hu : 0 < u) (hs : 100*q.m*q.y = (s:ℝ)+u) :
    ∃ r : ℝ, Trial (fun t => trialRate q.m q.y (s+t)) r ∧ (q.m:ℝ)*r ≤ 0.01 := by
  have h100 := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 100*q.m) q.hy.2
  have hsm : (s:ℝ) < 100*q.m := by linarith
  have hn : s < 100*q.m := by exact_mod_cast hsm
  have hm : q.m ≠ 0 := by omega
  have hm' : (0:ℝ) < q.m := by exact_mod_cast (by omega : 0 < q.m)
  have hplus : (s:ℝ)+1 ≤ 100*q.m := by exact_mod_cast Nat.succ_le_of_lt hn
  simp only [trialRate,ite_eq_right hm]
  refine ⟨1/(100*q.m),⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro t _
    unfold affL
    ring
  · rw [show ((s:ℝ)+1)/(100*q.m) - ((s:ℝ)+0)/(100*q.m) = 1/(100*q.m) by ring]
    exact (abs_of_nonneg (by positivity)).le
  · intro t ht
    have ht₀ := ht.1
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
  · norm_num
    field_simp
    exact le_rfl

end Reservations.Exterior.CertKernel.Mean
