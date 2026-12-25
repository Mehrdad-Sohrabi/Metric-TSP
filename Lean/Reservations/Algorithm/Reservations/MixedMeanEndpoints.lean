import Reservations.MixedMeanComplete

/-! The complete mixed grid implies the endpoint inequalities at all means. -/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open Finset PanelChart 
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500

attribute [local irreducible] atMean physicalTest sampleTest

theorem interior_grid {v : Knot} (input : Grid v)
    (mean : MeanCurvature v)
    (q : LawData) (hq : q.reduced ≤ 2.4) (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1)
    {s : ℕ} {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hs : 100*q.m*q.y = (s:ℝ)+u) (hs' : s+1 ≤ 100*q.m) :
    0 < atMean v q z (100*q.m*q.y) q.q₂ q.q₃ := by
  have hW : 0 ≤ 100*(q.q₂+q.q₃) := by linarith only [q.q₂_bounds.1,q.h₃]
  have hW' : 100*(q.q₂+q.q₃) ≤ 200 := by linarith only [q.q₂_bounds.2,q.q₃_bounds.2]
  have hV : ((100*q.k+s:ℕ):ℝ)+u+100*(q.q₂+q.q₃) ≤ 140 := by
    push_cast
    have hb : 1+q.M-(1-q.d) ≤ 2.4 := (le_max_right _ _).trans hq
    linarith only [hb,q.heq,hs]
  obtain ⟨x,y,cov⟩ := coupled_exists (V:=100*q.k+s) hu hu' hW hW' hV
  obtain ⟨a,ha,ha₂,ha₃⟩ := alpha_trial q
  obtain ⟨h₀,h₁⟩ := coupled_samples (q:=q) (s:=s) ha hu hu' hs cov
  have hx : 0.001 ≤ meanPath v q z s a x y 0 := by
    simp only [meanPath,add_zero,show affL 0 x y = x by simp [affL],atMean_node]
    exact input q.k q.m s _ _ _ _ h₀ (by omega) z hz hz1 q.y q.hy
  have hy : 0.001 ≤ meanPath v q z s a x y 1 := by
    simp only [meanPath,show affL 1 x y = y by simp [affL],
      show (s:ℝ)+1 = ((s+1:ℕ):ℝ) by push_cast; rfl,atMean_node]
    exact input q.k q.m (s+1) _ _ _ _ h₁ hs' z hz hz1 q.y q.hy
  have hc := mean q z hz hz1 s u a x y hu hu' hs ha cov
  have lower := interpolation_lower (u:=u) hc (by norm_num [meanBudget]) hx hy ⟨hu.le,hu'.le⟩
  rw [meanPath,← hs,cov.mix,ha₂,ha₃] at lower
  have hbudget : (0:ℝ) < 0.001 - meanBudget/8 := by norm_num [meanBudget]
  exact hbudget.trans_le lower

theorem at_valid_input {v : Knot} (input : Grid v)
    (mean : MeanCurvature v)
    (q : LawData) (hq : q.reduced ≤ 2.4) (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) :
    0 < physicalTest v q.M q.reduced q.M q.d q.q₂ q.q₃ (BinomialLaw.binLaw q.k q.m q.y) z := by
  rw [← atMean_true v q z]
  let r := (100:ℝ)*q.m*q.y
  let s := ⌊r⌋₊
  have hr : 0 ≤ r := mul_nonneg (by positivity) q.hy.1
  have hr' : r ≤ 100*q.m := mul_le_of_le_one_right (by positivity) q.hy.2
  have hs : (s:ℝ) ≤ r := Nat.floor_le hr
  refine hs.eq_or_lt.elim (fun h => ?_) (fun h => ?_)
  · have hs' : s ≤ 100*q.m := by exact_mod_cast (hs.trans hr')
    have hm : meshMean q.k s q.d q.q₂ q.q₃ = q.M := by
      unfold meshMean
      push_cast
      unfold r at h
      linarith only [q.heq,h]
    have adm : Sample q.k s q.M q.d q.q₂ q.q₃ := by
      refine ⟨q.dense.le,by rw [hm];norm_num,q.hd,q.h₃,q.h₃₂,q.q₂_bounds.2,?_⟩
      unfold meshMean at hm
      have hb : 1+q.M-(1-q.d) ≤ 2.4 := (le_max_right _ _).trans hq
      linarith only [hb,hm]
    change 0 < atMean v q z r q.q₂ q.q₃
    rw [← h,atMean_node]
    have hbudget : (0:ℝ) < 0.001 := by norm_num
    exact hbudget.trans_le (input q.k q.m s _ _ _ _ adm hs' z hz hz1 q.y q.hy)
  · have hlt : s < 100*q.m := by exact_mod_cast (h.trans_le hr')
    have hi : r < (s:ℝ)+1 := Nat.lt_floor_add_one r
    exact interior_grid input mean q hq z hz hz1 (sub_pos.mpr h)
      (by linarith only [hi]) (show 100*q.m*q.y = (s:ℝ)+(r-s) by unfold r;ring)
      (Nat.succ_le_of_lt hlt)

theorem condition_of_grid {v : Knot} (input : Grid v)
    (mean : MeanCurvature v) (q : LawData) (hq : q.reduced ≤ 2.4) :
    MixedChart.condition q v := by
  have ht (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) := by
    have h := (at_valid_input input mean q hq z hz hz1).le
    rw [physicalTest, unified_test v q.reduced _ q.M q.d q.q₂ q.q₃ (BinomialLaw.binLaw q.k q.m q.y) z] at h
    exact h
  dsimp only [MixedChart.condition]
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



theorem endpoints_of_grid (h : ∀ p ∈ inputs, Grid (decodeM p.1)) : MixedChart.Endpoints := by
  intro v hv q hq
  have safe := safe_table hv
  rw [table_decode] at hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  exact condition_of_grid (h p hp) (mean_curvature safe) q hq

#print axioms endpoints_of_grid

end Reservations.Exterior.CertKernel.Mixed
