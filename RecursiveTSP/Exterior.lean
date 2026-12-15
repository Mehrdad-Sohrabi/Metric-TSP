import TSPGap.Flow

/-!
Appendix C, from the estimates on the retained red and blue coins to an
acceptance rule. All constants below are exact real numbers. The inputs
specify the one-success estimates separately from the max-flow argument.
-/

noncomputable section

namespace RecursiveTSP
namespace Exterior

open Finset TSPGap

/-- The three supporting lines of Appendix C. -/
def lower (z : ℝ) : ℝ :=
  if z ≤ 1 / 3 then 0.36 * z - 0.042
  else if z ≤ 0.52 then 0.27 * z - 0.0124
  else 0.065 * z + 0.0944

/-- A cubic certificate for the tangent estimate, polynomialized. -/
theorem red_lower {b : ℝ} (hb : b ≤ 1) :
    (0.36 * b - 0.042) * (2 + b) ≤ b ^ 2 * (2 - b) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (b - 0.278)),
    sq_nonneg (42000 * b - 11179)]

/-- The three endpoint alternatives after multiplying through by positive
denominators. -/
private theorem three_bounds {z w : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1/2) (hwz : w ≤ z) :
    (2 + z) * lower z ≤ (2 - z) * (w*z + (1-2*w)*(z-w)) ∧
    3 * lower z ≤ w + (1-2*w)*(z-w) ∧
    (2 + (z-w)) * lower z ≤
      (2 + (z-w)) * w * (1-(z-w))^2 + (1-w)*(z-w)^2*(2-(z-w)) := by
  have hb : z-w ≤ 1 := by linarith
  have hred := mul_le_mul_of_nonneg_left (red_lower hb) (show 0 ≤ 1 - w by linarith)
  have h1 : 0 ≤ (2-z) * (4*w-1-z)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (2*w-z)^2 := sq_nonneg _
  have h3 : 0 ≤ w * (z-w-1/2)^2 := mul_nonneg hw (sq_nonneg _)
  have h4 : 0 ≤ (2.72*w - 1.36*z + 0.432)^2 := sq_nonneg _
  have hpos : 0 ≤ 2+(z-w) := by linarith
  by_cases hs : z ≤ 1/3
  · rw [lower, ite_eq_left hs]
    have hb' : z-w ≤ 1/3 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have hc : 0 ≤ (2-z) * (z-w) * (1-z-2*w) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith only [hc, red_lower hz']
    · linarith only [h2, mul_nonneg (sub_nonneg.mpr hs) hz, hs]
    · have hcoef : 0 ≤ (1-(z-w))^2 - 0.36*(z-w) - 0.318 := by
        linarith only [sq_nonneg (z-w-1/3), hb']
      linarith only [hred, mul_nonneg hpos (mul_nonneg hw hcoef)]
  have hz₀ : 1/3 ≤ z := le_of_not_ge hs
  suffices h : (2+z)*lower z ≤ (2-z)*(z-(1+z)^2/8) ∧
      6*lower z ≤ z*(2-z) ∧
      5.44 * lower z ≤ 5.44 * (0.36*z-0.042)-(1.36*z-0.432)^2 by
    obtain ⟨ha, hb'', hc⟩ := h
    have ht : lower z ≤ w*(1-(z-w))^2 + (1-w)*(0.36*(z-w)-0.042) := by
      linarith only [hc, h3, h4]
    exact ⟨by linarith only [ha,h1], by linarith only [hb'',h2],
      by linarith only [hred,mul_le_mul_of_nonneg_left ht hpos]⟩
  rw [lower, ite_eq_right hs]
  by_cases hm : z ≤ 0.52
  · rw [ite_eq_left hm]
    have hd := mul_nonneg (sub_nonneg.mpr hz₀) (sub_nonneg.mpr hm)
    exact ⟨by linarith only [hz₀,hm,hd,mul_nonneg hd (sub_nonneg.mpr hz')],
      by linarith only [hz₀,hm,hd], by linarith only [hz₀,hm,hd]⟩
  · rw [ite_eq_right hm]
    have hm' : 0.52 ≤ z := le_of_not_ge hm
    have hd := mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hz')
    exact ⟨by linarith only [hm',hz',hd,mul_nonneg hd (sub_nonneg.mpr hz')],
      by linarith only [hm',hz',hd], by linarith only [hm',hz',hd]⟩

/-- The retained count has mean q. H is the probability of exactly one
retained success, R of exactly one retained success which is red.
The red mean equals z-w. -/
theorem retained_bound {z w q H R : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1/2) (hwz : w ≤ z)
    (hzq : z ≤ q) (hq : q ≤ 1)
    (hH : q*(2-q) ≤ (2+q)*H)
    (hR₁ : (z-w)*(2-q-H) ≤ 2*R)
    (hR₂ : (z-w)*(2-(z-w))*(1-q+(z-w)) ≤ (2+(z-w))*R ∨
      (2/3 ≤ z-w ∧ 1-q+(z-w) ≤ 3*R)) :
    lower z ≤ w*H+(1-2*w)*R := by
  have hz := hw.trans hwz
  have hz' := hzq.trans hq
  have hb : 0 ≤ z-w := sub_nonneg.mpr hwz
  have h₂ : 0 ≤ 1-2*w := by linarith
  obtain ⟨ha,hb',hc⟩ := three_bounds hz hz' hw hw' hwz
  by_cases hr : (1-2*w)*(z-w) ≤ 2*w
  · have hmid : (2+q)*lower z ≤ (2-q)*(w*q + (1-2*w)*(z-w)) := by
      rcases hz'.eq_or_lt with ht | ht
      · have heq : q = 1 := by linarith
        rw [heq]
        linarith only [hb']
      apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
      have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq)
        (sub_nonneg.mpr hzq)) hw
      linarith only [mul_nonneg hp (sub_nonneg.mpr hz'),mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq),
        mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hzq)]
    have hqpos : 0 < 2+q := by linarith
    apply le_of_mul_le_mul_left _ hqpos
    linarith only [hmid, mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hr),
      mul_le_mul_of_nonneg_left hR₁ (mul_nonneg hqpos.le h₂)]
  · have hgt : 0 < (1-2*w)*(z-w)-2*w := sub_pos.mpr (not_le.mp hr)
    rcases hR₂ with hR₂ | ⟨hb₀,hR₃⟩
    case inr =>
      have hq₀ : 2/3 ≤ q := by linarith
      have hH₀ : 1/3 ≤ H := by
        apply le_of_mul_le_mul_left _ (show 0 < 2+q by linarith)
        linarith only [hH, mul_nonneg (sub_nonneg.mpr hq₀) (sub_nonneg.mpr hq)]
      have hR₀ : 2/9 ≤ R := by linarith only [hb₀,hR₃,hq]
      have hmax : lower z ≤ 1/6 := by
        unfold lower
        split_ifs <;> linarith
      linarith only [hmax, hw', mul_le_mul_of_nonneg_left hH₀ hw, mul_le_mul_of_nonneg_left hR₀ h₂]
    have hpos : 0 < z-w := by
      by_contra! h
      linarith only [mul_nonpos_of_nonneg_of_nonpos h₂ h, hw, hgt]
    have hbp : 0 < 2+(z-w) := by linarith
    have hdiff : 0 ≤ (1-w)*(z-w)*(2-(z-w))-w*(1-(z-w))*(2+(z-w)) := by
      have hwb : 0 ≤ (1-w)*(z-w)-w := by linarith only [hgt, hw, mul_nonneg hw hb]
      linarith only [mul_nonneg hwb (show 0 ≤ 2-(z-w) by linarith),
        mul_nonneg hw (sq_nonneg (z-w))]
    apply le_of_mul_le_mul_left _ hbp
    refine hc.trans ?_
    apply le_of_mul_le_mul_left _ hpos
    linarith only [mul_le_mul_of_nonneg_left hR₁ (mul_nonneg hw hbp.le),
      mul_le_mul_of_nonneg_left hR₂ hgt.le, mul_nonneg hb (mul_nonneg (sub_nonneg.mpr hq) hdiff)]

/-- The numerical target after paying for the two outer sets of arcs.
The excluded mass is bounded by τ = 0.02075. -/
def target (d : ℝ) : ℝ := 0.115 * (1 - 1.23 * (1-d-0.02075))

private theorem line_bound (d g m c : ℝ) (hd : 0 ≤ d)
    (hg : 0 ≤ g) (hg' : g ≤ 0.02)
    (h₁ : target d ≤ 0.99*d*(m*d+c))
    (h₂ : target d ≤ 0.99*d*(m*(d+0.02)+c-0.02*(d+0.02))) :
    target d ≤ 0.99*d*(m*(d+g)+c-g*(d+g)) := by
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hg'),
    mul_le_mul_of_nonneg_left h₂ hg,
    mul_nonneg hd (mul_nonneg hg (sub_nonneg.mpr hg'))]

/-- Exact discriminant checks for the three lines at the two extremal
values of g. The six squares use the derivative of the corresponding
quadratic in d. -/
theorem uncondition_bound {d g : ℝ} (hd : 0 ≤ d) (hg : 0 ≤ g) (hg' : g ≤ 0.02) :
    target d ≤ 0.99*d*(lower (d+g)-g*(d+g)) := by
  unfold lower
  split
  · apply line_bound d g 0.36 (-0.042) hd hg hg' <;> unfold target
    · linarith only [sq_nonneg (2*0.99*0.36*d-0.99*0.042-0.115*1.23)]
    · linarith only [sq_nonneg (0.99*(0.36-0.02)*(2*d+0.02)-0.99*0.042-0.115*1.23)]
  · split
    · apply line_bound d g 0.27 (-0.0124) hd hg hg' <;> unfold target
      · linarith only [sq_nonneg (2*0.99*0.27*d-0.99*0.0124-0.115*1.23)]
      · linarith only [sq_nonneg (0.99*(0.27-0.02)*(2*d+0.02)-0.99*0.0124-0.115*1.23)]
    · apply line_bound d g 0.065 0.0944 hd hg hg' <;> unfold target
      · linarith only [sq_nonneg (2*0.99*0.065*d+0.99*0.0944-0.115*1.23)]
      · linarith only [sq_nonneg (0.99*(0.065-0.02)*(2*d+0.02)+0.99*0.0944-0.115*1.23)]

/-- Per-cut input to the exterior-pair estimate. The probability of the
admissible rectangle is mass. The two prior conditions (connectivity,
then absence of forbidden and complementary labels) have probabilities
conn and miss. The variables q, w, H and R describe the retained count.
lossAny and lossRed bound the effects of undoing thinning. -/
structure CoinEstimate (d mass : ℝ) where
  g : ℝ
  w : ℝ
  q : ℝ
  H : ℝ
  R : ℝ
  conn : ℝ
  miss : ℝ
  lossAny : ℝ
  lossRed : ℝ
  g_nonneg : 0 ≤ g
  g_le : g ≤ 0.02
  w_nonneg : 0 ≤ w
  w_le : w ≤ 1/2
  w_bound : w ≤ d+g
  mean_lower : d+g ≤ q
  mean_upper : q ≤ 1
  one : q*(2-q) ≤ (2+q)*H
  red_moment : (d+g-w)*(2-q-H) ≤ 2*R
  red_cond : (d+g-w)*(2-(d+g-w))*(1-q+(d+g-w)) ≤ (2+(d+g-w))*R ∨
    (2/3 ≤ d+g-w ∧ 1-q+(d+g-w) ≤ 3*R)
  loss_any : lossAny ≤ g
  loss_red : lossRed ≤ g*(d+g-w)
  connected : 0.99 ≤ conn
  avoids : d ≤ miss
  pair : conn*miss*(w*(H-lossAny)+(1-2*w)*(R-lossRed)) ≤ mass

theorem CoinEstimate.bound {d mass : ℝ} (h : CoinEstimate d mass)
    (ht : 0 < target d) : target d ≤ mass := by
  have hd : 0 < d := by unfold target at ht; linarith
  have hC : 0.99*d ≤ h.conn*h.miss :=
    mul_le_mul h.connected h.avoids hd.le (by linarith [h.connected])
  have hH := retained_bound h.w_nonneg h.w_le h.w_bound h.mean_lower h.mean_upper
    h.one h.red_moment h.red_cond
  have hL : lower (d+h.g)-h.g*(d+h.g) ≤
      h.w*(h.H-h.lossAny)+(1-2*h.w)*(h.R-h.lossRed) := by
    linarith only [hH, mul_le_mul_of_nonneg_left h.loss_any h.w_nonneg,
      mul_le_mul_of_nonneg_left h.loss_red (show 0 ≤ 1-2*h.w by linarith [h.w_le]),
      mul_nonneg h.w_nonneg (mul_nonneg h.g_nonneg (sub_nonneg.mpr h.w_bound))]
  have hT := uncondition_bound hd.le h.g_nonneg h.g_le
  have hP : 0 ≤ lower (d+h.g)-h.g*(d+h.g) := by
    by_contra! he
    linarith only [ht,hT,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 0.99*d by positivity) he.le]
  exact hT.trans ((mul_le_mul hC hL hP ((show 0 ≤ 0.99*d by positivity).trans hC)).trans h.pair)

section Network

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The mass of the outer arcs before scaling. Rows and columns index
the two sides with forbidden labels already removed. -/
def outside (x : A → ℝ) (y : B → ℝ) (S : Finset A) (T : Finset B) : ℝ :=
  (∑ i ∈ Sᶜ, x i) + ∑ j ∈ Tᶜ, y j

/-- A randomized acceptance rule using only the two eligible labels.
J is the joint probability of the two labels and connectivity. -/
structure Acceptance (J : A → B → ℝ) (x : A → ℝ) (y : B → ℝ)
    (accept : A → B → ℝ) : Prop where
  prob : ∀ i j, accept i j ∈ Set.Icc (0:ℝ) 1
  total : (∑ i, ∑ j, J i j * accept i j) = 0.115
  row : ∀ i, (∑ j, J i j * accept i j) / 0.115 ≤ 1.23 * x i
  col : ∀ j, (∑ i, J i j * accept i j) / 0.115 ≤ 1.23 * y j

/-- Lemma 7.2, network stage. Only cuts with positive remaining demand
need input from the conditional distribution. The output specifies
the acceptance probability on every eligible label pair. -/
theorem acceptance_of_coins {J : A → B → ℝ} {x : A → ℝ} {y : B → ℝ}
    (hJ : ∀ i j, 0 ≤ J i j) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hcoins : ∀ (S : Finset A) (T : Finset B),
      let d := 1 - outside x y S T - 0.02075
      0 < target d → Nonempty (CoinEstimate d (∑ i ∈ S, ∑ j ∈ T, J i j))) :
    ∃ accept, Acceptance J x y accept := by
  let a := fun i => 0.115 * 1.23 * x i
  let b := fun j => 0.115 * 1.23 * y j
  have hc : ∀ S T, 0.115 ≤ cutCap J a b S T := by
    intro S T
    let d := 1 - outside x y S Tᶜ - 0.02075
    have hrect : target d ≤ ∑ i ∈ S, ∑ j ∈ Tᶜ, J i j := by
      rcases le_or_gt (target d) 0 with h | h
      · exact h.trans (sum_nonneg fun i _ => sum_nonneg fun j _ => hJ i j)
      · obtain ⟨c⟩ := hcoins S Tᶜ h
        exact c.bound h
    unfold target d outside at hrect
    rw [compl_compl] at hrect
    unfold cutCap a b
    rw [← mul_sum, ← mul_sum]
    linarith only [hrect]
  obtain ⟨f,hf,hm⟩ := exists_flow_of_cut hJ (fun i => mul_nonneg (by norm_num) (hx i))
    (fun j => mul_nonneg (by norm_num) (hy j)) (by norm_num : (0:ℝ) ≤ 0.115) hc
  let accept := fun i j => f i j / J i j
  have heq (i : A) (j : B) : J i j * accept i j = f i j := by
    by_cases hz : J i j = 0
    · have hfz : f i j = 0 := le_antisymm ((hf.le_cap i j).trans_eq hz) (hf.nonneg i j)
      rw [hz, zero_mul, hfz]
    · exact mul_div_cancel₀ (f i j) hz
  refine ⟨accept, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨div_nonneg (hf.nonneg i j) (hJ i j), ?_⟩
    rcases (hJ i j).eq_or_lt with hz | hz
    · unfold accept
      rw [← hz, div_zero]
      norm_num
    · exact (div_le_one hz).mpr (hf.le_cap i j)
  · simp_rw [heq]
    exact hm
  · intro i
    simp_rw [heq]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 0.115)).mpr
    have hr := hf.row i
    linarith only [hr]
  · intro j
    simp_rw [heq]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 0.115)).mpr
    have hr := hf.col j
    linarith only [hr]

end Network
end Exterior
end RecursiveTSP
