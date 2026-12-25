import Reservations.RegionalBridge

/-!
# Matching real price expressions to the two schedules
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Score
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

private theorem u_if (p : Prop) [Decidable p] (x y : Tariff) :
    (if p then x else y).u = if p then x.u else y.u := by split <;> rfl
private theorem v_if (p : Prop) [Decidable p] (x y : Tariff) :
    (if p then x else y).v = if p then x.v else y.v := by split <;> rfl

theorem mixed_fields (z : ℝ) :
    (mixedPlan z Λ ρ).β = 0.516 ∧ (mixedPlan z Λ ρ).γ = γ true z := by
  unfold mixedPlan
  split_ifs <;> exact ⟨rfl,rfl⟩

theorem plain_fields (z e : ℝ) :
    (plainPlan z Λ ρ e).β = e ∧ (plainPlan z Λ ρ e).γ = γ false z := by
  norm_num [plainPlan,γ]
  split_ifs <;> first | exact ⟨rfl,rfl⟩ | linarith

theorem mixed_lower (z : ℝ) : lower true z 0.516 = (mixedPlan z Λ ρ).u := by
  norm_num [u_if,lower,upper,extraG,mixedG,tiny,mixedPlan,rampRow,flatRow,mixedRow,lastRow,
    rampU,rampG,Score.initial,upperSlope]
  by_cases a : z ≤ 3/10
  · rw [ite_eq_left a,ite_eq_left (show z ≤ 67/200 by linarith),
      ite_eq_right (show ¬(3/10 < z ∧ z ≤ 33/100) from fun h => (not_lt_of_ge a h.1))]
  rw [ite_eq_right a]
  by_cases d : z ≤ 33/100
  · rw [ite_eq_left d,ite_eq_left (show z ≤ 67/200 by linarith),
      ite_eq_left (show 3/10 < z ∧ z ≤ 33/100 from ⟨lt_of_not_ge a,d⟩)]
  rw [ite_eq_right d,ite_eq_right (show ¬(3/10 < z ∧ z ≤ 33/100) from fun h => d h.2)]
  by_cases hh : z ≤ 67/200
  · rw [ite_eq_left hh,ite_eq_left hh]
  rw [ite_eq_right hh,ite_eq_right hh]
  by_cases hh : z ≤ 71/200
  · rw [ite_eq_left hh,ite_eq_left hh]
  rw [ite_eq_right hh,ite_eq_right hh]
  by_cases hh : z ≤ 9/25
  · rw [ite_eq_left hh,ite_eq_left hh]
  rw [ite_eq_right hh,ite_eq_right hh]
  by_cases hh : z ≤ 21/50
  · rw [ite_eq_left hh,ite_eq_left hh]
  rw [ite_eq_right hh,ite_eq_right hh]
  by_cases hh : z ≤ 23/50
  · rw [ite_eq_left hh,ite_eq_left hh]
  rw [ite_eq_right hh,ite_eq_right hh]
  by_cases hh : z ≤ 99/200
  · rw [ite_eq_left hh,ite_eq_left hh]
  rw [ite_eq_right hh,ite_eq_right hh]
  by_cases hh : z ≤ 3/5
  · rw [ite_eq_left hh,ite_eq_left hh] <;> ring
  rw [ite_eq_right hh,ite_eq_right hh]
  by_cases hh : z ≤ 7/10
  · rw [ite_eq_left hh,ite_eq_left hh] <;> ring
  rw [ite_eq_right hh,ite_eq_right hh]
  by_cases hh : z ≤ 3/4
  · rw [ite_eq_left hh,ite_eq_left hh] <;> ring
  rw [ite_eq_right hh,ite_eq_right hh]
  by_cases hh : z ≤ 9/10
  · rw [ite_eq_left hh,ite_eq_left hh] <;> ring
  rw [ite_eq_right hh,ite_eq_right hh]
  ring

theorem plain_lower (z e : ℝ) : lower false z e = (plainPlan z Λ ρ e).u := by
  norm_num [u_if,lower,upper,extraG,plainG,tiny,plainPlan,rampRow,flatRow,plainRow,lastRow,
    rampU,rampG,Score.initial,upperSlope,nonW]
  split_ifs <;> ring

theorem mixed_high_g {z : ℝ} (hz : 0.90 < z) :
    extraG true z = (0.106-0.04*z)/(1-0.125) := by
  norm_num [extraG,mixedG,tiny] at hz ⊢
  rw [ite_eq_right (show ¬ z ≤ 3/10 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 33/100 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 67/200 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 71/200 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 9/25 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 21/50 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 23/50 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 99/200 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 3/5 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 7/10 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 3/4 by linarith only [hz])]
  rw [ite_eq_right (show ¬ z ≤ 9/10 by linarith only [hz])]
  ring

theorem mixed_fallback (z : ℝ) : fallback true z 0.516 = (mixedPlan z Λ ρ).v := by
  by_cases h : z ≤ 0.90
  · unfold fallback
    rw [ite_eq_left h]
    norm_num [v_if,limit,γ,ordinaryFallback,mixedPlan,rampRow,flatRow,mixedRow,lastRow,mixedV] at h ⊢
    split_ifs <;> first | rfl | exfalso; linarith
  · unfold fallback upper
    rw [ite_eq_right h,ite_eq_right (show ¬ z ≤ 0.60 by linarith),mixed_high_g (lt_of_not_ge h)]
    unfold mixedPlan
    split_ifs <;> first | rfl | exfalso; linarith

theorem plain_fallback (z e : ℝ) : fallback false z e = (plainPlan z Λ ρ e).v := by
  norm_num [v_if,fallback,limit,γ,ordinaryFallback,upper,extraG,plainG,tiny,plainPlan,
    rampRow,flatRow,plainRow,lastRow,nonV,nonDeficit,nonG,nonW,lastV,upperSlope]
  split_ifs <;> first | ring1 | (exfalso; linarith)

theorem fields (mix : Bool) (z e : ℝ) (h : mix = true → e = 0.516) :
    (menu mix z e).β = e ∧ (menu mix z e).γ = γ mix z ∧
    lower mix z e = (menu mix z e).u ∧ fallback mix z e = (menu mix z e).v := by
  cases mix
  · exact ⟨(plain_fields z e).1,(plain_fields z e).2,plain_lower z e,plain_fallback z e⟩
  · rw [h rfl]
    exact ⟨(mixed_fields z).1,(mixed_fields z).2,mixed_lower z,mixed_fallback z⟩

theorem strong_fields (mix : Bool) (z e : ℝ) (hz : 0.934 ≤ z) (he : mix = true → e = 0.516)
    (ep : mix = false → 0.53 ≤ e ∧ e ≤ 0.69) :
    let r := menu mix z e
    Last z e (γ mix z) r.w ∧ r.t = 0.125 ∧
    strongFallback mix z e = strongV z e r.w := by
  cases mix
  · have d := ep rfl
    have h : menu false z e = lastRow z Λ e 0 (0.135-0.10*z) := by
      simp only [menu,Bool.false_eq_true,ite_false,plainPlan]
      split_ifs <;> first | rfl | exfalso; linarith
    have g : γ false z = 0 := by
      simp only [γ,Bool.false_eq_true,ite_false]
      split_ifs <;> first | rfl | exfalso; linarith
    dsimp only
    rw [h,g]
    refine ⟨Last.plain d.1 d.2,rfl,?_⟩
    unfold strongFallback strongV upper upperSlope
    congr 2
    norm_num [extraG,plainG,lastRow,tiny] at hz ⊢
    split_ifs <;> first | ring1 | exfalso; linarith
  · rw [he rfl]
    have h : menu true z 0.516 = lastRow z Λ 0.516 0.015 (0.106-0.04*z) := by
      simp only [menu,ite_true,mixedPlan]
      split_ifs <;> first | rfl | exfalso; linarith
    dsimp only
    rw [h]
    refine ⟨Last.mixed,rfl,?_⟩
    unfold strongFallback strongV upper upperSlope
    rw [mixed_high_g (by linarith : 0.90 < z)]
    rfl

end Reservations.Exterior.Controls.Region
