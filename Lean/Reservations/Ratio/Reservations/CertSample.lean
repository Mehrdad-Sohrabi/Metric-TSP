import Reservations.CertNode
import Reservations.CertReciprocal
import Reservations.CertInterpolation

/-!
# From all checked trial counts to an arbitrary count at a sampled mean

`ReciprocalCurvature` isolates the analytic estimate in the reciprocal
variable. It concerns the explicit continuation on a single interval
with endpoints at two reciprocal nodes, rescaled to [0,1].
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset PanelChart
set_option maxHeartbeats 180000
set_option maxRecDepth 5500

structure Sample (k s : ℕ) (M d q₂ q₃ : ℝ) : Prop where
  dense : 0.8 ≤ M
  close : |meshMean k s d q₂ q₃ - M| ≤ 0.01
  hd : 0 ≤ d ∧ d ≤ 1
  h₃ : 0 ≤ q₃
  h₃₂ : q₃ ≤ q₂
  h₂ : q₂ ≤ 1
  pressure : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 4

theorem Sample.le {k s : ℕ} {M d q₂ q₃ : ℝ} (h : Sample k s M d q₂ q₃) : s ≤ 300 := by
  have hv : ((100*k+s:ℕ):ℝ) ≤ 300 := by linarith only [h.h₃,h.h₃₂,h.pressure]
  have hn : 100*k+s ≤ 300 := by exact_mod_cast hv
  omega

def sampleTest (v : Knot) (k s : ℕ) (M d q₂ q₃ : ℝ) (z : Fin 8 → ℝ) (py : Fin 6 → ℝ) :=
  physicalTest v M (meshExit k s q₂ q₃) (meshMean k s d q₂ q₃) d q₂ q₃ py z

def recipBudget : ℝ := 704*4*(1+0.70*4)*(1/2000)^2

def ReciprocalCurvature (v : Knot) : Prop :=
  ∀ (k s : ℕ) (M d q₂ q₃ : ℝ), Sample k s M d q₂ q₃ →
  ∀ (z : Fin 8 → ℝ), (∀ i, 0 ≤ z i) → ∑ i,z i = 1 →
  ∀ (l h : ℕ), TrialNode l → TrialNode h → 65 ≤ l → (h = 0 ∨ 65 ≤ h) →
    (1:ℝ)/h ≤ 1/(l:ℝ) → (1:ℝ)/l - 1/(h:ℝ) ≤ 1/2000 →
    Curvature (fun t => sampleTest v k s M d q₂ q₃ z
      (capped k (continuation s (affL t (1/h) (1/l))))) recipBudget

def trialRate (m : ℕ) (y s : ℝ) := if m = 0 then y else s/(100*m)

theorem at_sample {E : Endpoint} {v : Knot} (ok : ValidInput E v)
    (checks : NodeChecks E) (curv : ReciprocalCurvature v)
    {m k s : ℕ} {M d q₂ q₃ : ℝ} (adm : Sample k s M d q₂ q₃) (hs : s ≤ 100*m)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) (y : ℝ) :
    0.002 - recipBudget/8 ≤
      sampleTest v k s M d q₂ q₃ z (BinomialLaw.binLaw k m (trialRate m y s)) := by
  have h₀ : 0.002 - recipBudget/8 ≤ (0.002:ℝ) := by norm_num [recipBudget]
  have hs₀ := adm.le
  have hnode (n : ℕ) (hn : TrialNode n) (hp : n = 0 ∨ s ≤ 100*n) :
      0.002 ≤ sampleTest v k s M d q₂ q₃ z (nodeLaw k n s) :=
    physical_node (k:=k) (n:=n) (s:=s) ok (checks n hn ⟨s,by omega⟩ hp) adm.dense adm.close adm.hd adm.h₃ adm.h₃₂
      adm.h₂ adm.pressure z hz hz1
  by_cases hm : m = 0
  · subst m
    have h := hnode 1 (.inl ⟨le_rfl,by decide⟩) (by omega)
    have : s = 0 := by omega
    subst s
    rw [trialRate,ite_eq_left rfl, ← no_trials k y]
    exact h₀.trans h
  rw [trialRate,ite_eq_right hm, ← nodeLaw_eq (by omega : 0 < m) k s]
  by_cases small : m ≤ 65
  · exact h₀.trans (hnode m (.inl ⟨by omega,small⟩) (.inr hs))
  obtain ⟨l,h,hl,hh,hₗ,hₕ,hlo,hhi,width⟩ := reciprocal_cover (by omega : 65 ≤ m)
  obtain ⟨t,ht,he⟩ := fraction hlo hhi
  have hc := curv k s M d q₂ q₃ adm z hz hz1 l h hl hh hₗ hₕ (hlo.trans hhi) width
  have ha := hnode h hh (by omega)
  have hb := hnode l hl (by omega)
  have a : 0.002 ≤ sampleTest v k s M d q₂ q₃ z
      (capped k (continuation s (affL 0 (1/h) (1/l)))) := by
    rw [show affL 0 (1/h) (1/l) = 1/(h:ℝ) by simp [affL],continuation_node hₕ]
    exact ha
  have b : 0.002 ≤ sampleTest v k s M d q₂ q₃ z
      (capped k (continuation s (affL 1 (1/h) (1/l)))) := by
    rw [show affL 1 (1/h) (1/l) = 1/(l:ℝ) by simp [affL],continuation_node (.inr hₗ)]
    exact hb
  have htest := interpolation_lower (A:=0.002) (u:=t) hc (by norm_num [recipBudget]) a b ht
  rw [he,continuation_node (.inr (by omega : 65 ≤ m))] at htest
  exact htest

end Reservations.Exterior.CertKernel
