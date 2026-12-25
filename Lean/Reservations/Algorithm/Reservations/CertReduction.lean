import Reservations.CertPath

/-!
# Exterior reduction to table arithmetic, mesh checks and two derivative bounds

`endpoints_of_grid` quantifies over the 21 positive nonmixed knots. It
uses both types of interpolation. The required curvature bounds are on
explicit scalar functions over the unit interval. All zeroth-order
inequalities are reduced to the integer checker and its finite input
comparisons.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset PanelChart
set_option maxHeartbeats 650000
-- Keep the eight-dimensional finite sums folded during case splits.
attribute [local irreducible] atMean physicalTest sampleTest
set_option maxRecDepth 5000

def meanBudget : ℝ := 121*(0.01)^2

def MeanCurvature (v : Knot) : Prop :=
  ∀ (q : LawData) (z : Fin 8 → ℝ), (∀ i, 0 ≤ z i) → ∑ i,z i = 1 →
    ∀ (s : ℕ) (u a x y : ℝ), 0 < u → u < 1 → 100*q.m*q.y = (s:ℝ)+u →
      (0 ≤ a ∧ a ≤ 1) → Coupled (100*q.k+s) u (100*(q.q₂+q.q₃)) x y →
      Curvature (meanPath v q z s a x y) meanBudget

def gridInput (v : Knot) : Prop := ∃ E : Endpoint, ValidInput E v ∧ NodeChecks E

def finiteChecks : Prop := ∀ t ∈ specs, gridInput (decode t)

def meanEstimates : Prop := ∀ t ∈ specs, MeanCurvature (decode t)

def reciprocalEstimates : Prop := ∀ t ∈ specs, ReciprocalCurvature (decode t)

theorem interior_grid {v : Knot} (input : gridInput v)
    (mean : MeanCurvature v) (recip : ReciprocalCurvature v)
    (q : LawData) (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1)
    {s : ℕ} {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hs : 100*q.m*q.y = (s:ℝ)+u) (hs' : s+1 ≤ 100*q.m) :
    0 < atMean v q z (100*q.m*q.y) q.q₂ q.q₃ := by
  obtain ⟨E,ok,checks⟩ := input
  have hW : 0 ≤ 100*(q.q₂+q.q₃) := by linarith only [q.q₂_bounds.1,q.h₃]
  have hW' : 100*(q.q₂+q.q₃) ≤ 200 := by linarith only [q.q₂_bounds.2,q.q₃_bounds.2]
  have hV : ((100*q.k+s:ℕ):ℝ)+u+100*(q.q₂+q.q₃) ≤ 300 := by
    push_cast
    linarith only [q.bound,q.heq,hs]
  obtain ⟨x,y,cov⟩ := coupled_exists (V:=100*q.k+s) hu hu' hW hW' hV
  obtain ⟨a,ha,ha₂,ha₃⟩ := alpha_trial q
  obtain ⟨h₀,h₁⟩ := coupled_samples (q:=q) (s:=s) ha hu hu' hs cov
  have hx : 0.002 - recipBudget/8 ≤ meanPath v q z s a x y 0 := by
    simp only [meanPath,add_zero,show affL 0 x y = x by simp [affL],atMean_node]
    exact at_sample (m:=q.m) (s:=s) ok checks recip h₀ (by omega) z hz hz1 q.y
  have hy : 0.002 - recipBudget/8 ≤ meanPath v q z s a x y 1 := by
    simp only [meanPath,show affL 1 x y = y by simp [affL],
      show (s:ℝ)+1 = ((s+1:ℕ):ℝ) by push_cast; rfl,atMean_node]
    exact at_sample (m:=q.m) (s:=s+1) ok checks recip h₁ hs' z hz hz1 q.y
  have hc := mean q z hz hz1 s u a x y hu hu' hs ha cov
  have lower := interpolation_lower (u:=u) hc (by norm_num [meanBudget]) hx hy ⟨hu.le,hu'.le⟩
  rw [meanPath,← hs,cov.mix,ha₂,ha₃] at lower
  have hbudget : (0:ℝ) < 0.002 - recipBudget/8 - meanBudget/8 := by norm_num [recipBudget,meanBudget]
  exact hbudget.trans_le lower

theorem at_valid_input {v : Knot} (input : gridInput v)
    (mean : MeanCurvature v) (recip : ReciprocalCurvature v)
    (q : LawData) (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) :
    0 < physicalTest v q.M q.reduced q.M q.d q.q₂ q.q₃ (BinomialLaw.binLaw q.k q.m q.y) z := by
  rw [← atMean_true v q z]
  let r := (100:ℝ)*q.m*q.y
  let s := ⌊r⌋₊
  have hr : 0 ≤ r := mul_nonneg (by positivity) q.hy.1
  have hr' : r ≤ 100*q.m := mul_le_of_le_one_right (by positivity) q.hy.2
  have hs : (s:ℝ) ≤ r := Nat.floor_le hr
  refine hs.eq_or_lt.elim (fun h => ?_) (fun h => ?_)
  · obtain ⟨E,ok,checks⟩ := input
    have hs' : s ≤ 100*q.m := by exact_mod_cast (hs.trans hr')
    have hm : meshMean q.k s q.d q.q₂ q.q₃ = q.M := by
      unfold meshMean
      push_cast
      unfold r at h
      linarith only [q.heq,h]
    have adm : Sample q.k s q.M q.d q.q₂ q.q₃ := by
      refine ⟨q.dense.le,by rw [hm];norm_num,q.hd,q.h₃,q.h₃₂,q.q₂_bounds.2,?_⟩
      unfold meshMean at hm
      linarith only [q.bound,hm]
    change 0 < atMean v q z r q.q₂ q.q₃
    rw [← h,atMean_node]
    have hbudget : (0:ℝ) < 0.002 - recipBudget/8 := by norm_num [recipBudget]
    exact hbudget.trans_le (at_sample (m:=q.m) (s:=s) ok checks recip adm hs' z hz hz1 q.y)
  · have hlt : s < 100*q.m := by exact_mod_cast (h.trans_le hr')
    have hi : r < (s:ℝ)+1 := Nat.lt_floor_add_one r
    exact interior_grid input mean recip q z hz hz1 (sub_pos.mpr h)
      (by linarith only [hi]) (show 100*q.m*q.y = (s:ℝ)+(r-s) by unfold r;ring)
      (Nat.succ_le_of_lt hlt)

theorem condition_of_grid {v : Knot} (input : gridInput v)
    (mean : MeanCurvature v) (recip : ReciprocalCurvature v) (q : LawData) :
    q.condition v := by
  have ht (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) := by
    have h := (at_valid_input input mean recip q z hz hz1).le
    rw [physicalTest, unified_test v q.reduced _ q.M q.d q.q₂ q.q₃ (BinomialLaw.binLaw q.k q.m q.y) z] at h
    exact h
  dsimp only [LawData.condition]
  split
  · next flag =>
      intro z hz hz1
      have h := ht z hz hz1
      rw [ite_eq_left flag] at h
      exact h
  · next flag =>
      intro z hz hz1
      have h := ht z hz hz1
      rw [ite_eq_right flag] at h
      exact h

theorem endpoints_of_grid (checks : finiteChecks)
    (mean : meanEstimates) (recip : reciprocalEstimates) : Endpoints :=
  fun t ht => condition_of_grid (checks t ht) (mean t ht) (recip t ht)

end Reservations.Exterior.CertKernel
