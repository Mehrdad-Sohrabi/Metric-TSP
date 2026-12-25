import Reservations.MixedCoverage
import Reservations.UltraPanels

noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open PanelChart Finset Ultra
set_option maxHeartbeats 420000
set_option maxRecDepth 8500
set_option exponentiation.threshold 20000

attribute [local irreducible] Ultra.em0 Ultra.choose Ultra.trial emK pick Ultra.charge Ultra.bnd Ultra.top Ultra.tab

theorem mesh_sound (sound : RawSound) {T : Packed} {E : Endpoint} {n : Generic.Bands} {s k : ℕ}
    (tables : Linked E T k n.p)
    (hmin : E.pmin = 200) (hmax : E.pmax = 240)
    (pass : Ultra.lawOK E T n s k = true) {d q₂ q₃ : ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 2.4) :
    ∃ (l h j t : ℕ) (u : ℝ), Contains (100*k+s) (100*(q₂+q₃)) (100*d) l h j t ∧
      (0 ≤ u ∧ u ≤ 1) ∧ affL u l h = 100*(q₂+q₃) ∧
      ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
        let B := Generic.meshBox E n s k l h j t
        (B.margin : ℝ) / 10^8 * (∑ i, z i)^2 ≤
          meshForm B u (meshExit k s q₂ q₃) (meshMean k s d q₂ q₃) d q₂ q₃ z := by
  have hv : 100*k+s ≤ 140 := by
    have : ((100*k+s:ℕ):ℝ) ≤ 140 := by linarith
    exact_mod_cast this
  obtain ⟨l,h,j,t,cov,accepted⟩ := law_leaf (k:=k) (w:=100*(q₂+q₃)) (d:=100*d)
    hmin hmax pass hv (by linarith) (by linarith) (by linarith)
    (by linarith [hd.1]) (by linarith [hd.2])
  obtain ⟨δ,u,α,hδ,hu,hα,hwu,hD,hM,hP,hY,hZ⟩ :=
    coordinates (p:=n.p) (A:=Generic.shiftedZero k n s) (k:=k) hmin h₃ h₃₂ h₂ cov
  refine ⟨l,h,j,t,u,cov,hu,hwu,?_⟩
  intro z hz B
  have hle : j ≤ t := by exact_mod_cast cov.dlo.trans cov.dhi
  have hA := Generic.shiftedZero_le (s:=s) k n
  dsimp only [leafTest] at accepted
  have rep := tables (Nat.sub (Nat.add 100 (Nat.add (100*k+s) l)) (Nat.add t 1))
  have lb := Ultra.trial_sound sound (V := 100*k+s) (lo := l) (hi := h) (dl := j) (dh := t) rep hA (cov.piece.1.trans cov.piece.2.1)
    cov.piece.2.1 (hle.trans cov.upper) cov.upper accepted z hz hδ hu hα
  change (B.margin:ℝ) / 10^8 * (∑ i,z i)^2 ≤ B.realForm z δ u α at lb
  change affL δ B.reals.dl B.reals.dh / 100 = d at hD
  change (affL u B.reals.m0 B.reals.m1 - affL δ B.reals.dl B.reals.dh)/100 =
    meshMean k s d q₂ q₃ at hM
  change affL u B.reals.p0 B.reals.p1 / 100 = meshExit k s q₂ q₃ at hP
  change YL B.reals α u / 200 = q₂ at hY
  change ZL B.reals α u / 200 = q₃ at hZ
  simp only [IntBox.realForm,hP,hM,hD,hY,hZ] at lb
  exact lb

end Reservations.Exterior.CertKernel.Mixed
