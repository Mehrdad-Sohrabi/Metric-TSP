import Reservations.CountRays
import Reservations.RecipCost
import Reservations.MeanComplete

/-!
# The nonmixed test via the combined mean

All shifts and all finite counts use the same six-point shape test.
The only sample coordinate is V = 100k + s, from zero through 300.
The proof still needs the mean interpolation argument, but uses no
reciprocal interpolation and no Poisson test.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Count
open Finset PanelChart BinomialLaw
set_option maxHeartbeats 1150000
set_option maxRecDepth 5000

def payoff (v : Knot) (M P m d q₂ q₃ : ℝ) (z : Fin 8 → ℝ) (j : Fin 6) :=
  P - m*priceAt v P - 0.002 -
    Recip.cost P m d q₂ q₃ (fun o => bilinear z (physical v M o)) j

theorem sum_eq (v : Knot) (M P m d q₂ q₃ : ℝ) (z : Fin 8 → ℝ) (hz1 : ∑ i,z i = 1)
    (p : Fin 6 → ℝ) (hp : ∑ j,p j = 1) :
    ∑ j, p j*payoff v M P m d q₂ q₃ z j = physicalTest v M P m d q₂ q₃ p z - 0.002 := by
  rw [Recip.cost_eq _ _ _ _ _ _ _ _ _ hz1]
  simp only [payoff,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]
  ring

def Sampled (v : Knot) : Prop :=
  ∀ (V : ℕ) (M d q₂ q₃ : ℝ), Sample 0 V M d q₂ q₃ →
  ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) → ∑ i,z i = 1 →
  ∀ w : Vector, Ray (V/100) w →
    0 ≤ w.dot (payoff v M (meshExit 0 V q₂ q₃) (meshMean 0 V d q₂ q₃) d q₂ q₃ z)

theorem at_sample {v : Knot} (h : Sampled v) {k m s : ℕ} {M d q₂ q₃ : ℝ}
    (adm : Sample k s M d q₂ q₃) (hs : s ≤ 100*m)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) (y : ℝ) (hy : 0 ≤ y ∧ y ≤ 1) :
    0.002 ≤ sampleTest v k s M d q₂ q₃ z (binLaw k m (trialRate m y s)) := by
  let V := 100*k+s
  have had : Sample 0 V M d q₂ q₃ := by
    refine ⟨adm.dense,?_,adm.hd,adm.h₃,adm.h₃₂,adm.h₂,?_⟩
    · simpa [meshMean,V] using adm.close
    · simpa [V] using adm.pressure
  have htr : 0 ≤ trialRate m y s ∧ trialRate m y s ≤ 1 := by
    by_cases hm : m = 0
    · simpa [trialRate,hm] using hy
    · have hs' : (s:ℝ) ≤ 100*m := by exact_mod_cast hs
      have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      rw [trialRate,ite_eq_right hm]
      exact ⟨by positivity,(div_le_one (by positivity)).mpr hs'⟩
  have he : (k:ℝ) + m*trialRate m y s = V/100 := by
    unfold V
    push_cast
    by_cases hm : m = 0
    · have h₀ : s = 0 := by omega
      rw [hm,h₀];push_cast;ring
    · have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      rw [trialRate,ite_eq_right hm]
      field_simp
  have hp := shape k m htr
  rw [he] at hp
  have hw := hp.certify (tests_of_rays (h V M d q₂ q₃ had z hz hz1))
  rw [sum_eq _ _ _ _ _ _ _ _ hz1 _ hp.sum] at hw
  simpa [sampleTest,V,meshMean,meshExit] using sub_nonneg.mp hw

attribute [local irreducible] atMean physicalTest sampleTest

theorem interior_grid {v : Knot} (input : Sampled v)
    (mean : MeanCurvature v)
    (q : LawData) (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1)
    {s : ℕ} {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hs : 100*q.m*q.y = (s:ℝ)+u) (hs' : s+1 ≤ 100*q.m) :
    0 < atMean v q z (100*q.m*q.y) q.q₂ q.q₃ := by
  have hW : 0 ≤ 100*(q.q₂+q.q₃) := by linarith only [q.q₂_bounds.1,q.h₃]
  have hW' : 100*(q.q₂+q.q₃) ≤ 200 := by linarith only [q.q₂_bounds.2,q.q₃_bounds.2]
  have hV : ((100*q.k+s:ℕ):ℝ)+u+100*(q.q₂+q.q₃) ≤ 300 := by
    push_cast
    linarith only [q.bound,q.heq,hs]
  obtain ⟨x,y,cov⟩ := coupled_exists (V:=100*q.k+s) hu hu' hW hW' hV
  obtain ⟨a,ha,ha₂,ha₃⟩ := alpha_trial q
  obtain ⟨h₀,h₁⟩ := coupled_samples (q:=q) (s:=s) ha hu hu' hs cov
  have hx : 0.002 ≤ meanPath v q z s a x y 0 := by
    simp only [meanPath,add_zero,show affL 0 x y = x by simp [affL],atMean_node]
    exact at_sample (m:=q.m) (s:=s) input h₀ (by omega) z hz hz1 q.y q.hy
  have hy : 0.002 ≤ meanPath v q z s a x y 1 := by
    simp only [meanPath,show affL 1 x y = y by simp [affL],
      show (s:ℝ)+1 = ((s+1:ℕ):ℝ) by push_cast; rfl,atMean_node]
    exact at_sample (m:=q.m) (s:=s+1) input h₁ hs' z hz hz1 q.y q.hy
  have hc := mean q z hz hz1 s u a x y hu hu' hs ha cov
  have lower := interpolation_lower (u:=u) hc (by norm_num [meanBudget]) hx hy ⟨hu.le,hu'.le⟩
  rw [meanPath,← hs,cov.mix,ha₂,ha₃] at lower
  have hbudget : (0:ℝ) < 0.002 - meanBudget/8 := by norm_num [meanBudget]
  exact hbudget.trans_le lower

theorem at_valid_input {v : Knot} (input : Sampled v)
    (mean : MeanCurvature v)
    (q : LawData) (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) :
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
      linarith only [q.bound,hm]
    change 0 < atMean v q z r q.q₂ q.q₃
    rw [← h,atMean_node]
    have hbudget : (0:ℝ) < 0.002 := by norm_num
    exact hbudget.trans_le (at_sample (m:=q.m) (s:=s) input adm hs' z hz hz1 q.y q.hy)
  · have hlt : s < 100*q.m := by exact_mod_cast (h.trans_le hr')
    have hi : r < (s:ℝ)+1 := Nat.lt_floor_add_one r
    exact interior_grid input mean q z hz hz1 (sub_pos.mpr h)
      (by linarith only [hi]) (show 100*q.m*q.y = (s:ℝ)+(r-s) by unfold r;ring)
      (Nat.succ_le_of_lt hlt)

theorem condition_of_grid {v : Knot} (input : Sampled v)
    (mean : MeanCurvature v) (q : LawData) :
    q.condition v := by
  have ht (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) := by
    have h := (at_valid_input input mean q z hz hz1).le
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


theorem endpoints_of_samples (h : ∀ t ∈ specs, Sampled (decode t)) : Endpoints :=
  fun t ht => condition_of_grid (h t ht) (Mean.mean_estimates t ht)

end Reservations.Exterior.CertKernel.Count
