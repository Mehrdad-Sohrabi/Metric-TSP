import Reservations.CertCoordinates
import Reservations.CertPoisson
import Reservations.CertPoissonTop

/-!
# From a successful mesh node to the real form

The `lawOK` hypothesis is one exact Boolean test for a fixed knot and
a fixed choice of n and s. Within that node the shift k and the three
Bernoulli probabilities are free. All subdivisions, the eight coordinates
and the 45 controls are taken into account. The prices and charge entries
are still those in the table sent to the checker.
-/

noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

def meshPoint (n s : ℕ) : ℕ → ℝ :=
  match n with
  | 0 => poiPoint s
  | m+1 => binPoint (m+1) s

theorem law_probs {E : Endpoint} {n s : ℕ} (pass : lawOK E n s = true) :
    (probs n s).Bounds (meshPoint n s) := by
  cases n with
  | zero => exact probsP_bounds s
  | succ n =>
    have h := (Bool.and_eq_true_iff.mp pass).1
    have hn : s ≤ 100*(n+1) := by
      change (false || Nat.ble s (Nat.mul 100 (n+1))) = true at h
      rw [Bool.false_or, Nat.ble_eq] at h
      exact h
    exact probsB_bounds (Nat.succ_pos _) hn

def shiftedZero (k n s : ℕ) := cond (Nat.beq k 0) (probs n s).h0 0

theorem shiftedZero_le (k n : ℕ) {s : ℕ} (hs : s ≤ 300) :
    shiftedZero k n s ≤ 100000000 := by
  unfold shiftedZero
  cases Nat.beq k 0
  · exact Nat.zero_le _
  · exact probs_top hs

theorem shiftedZero_bound {E : Endpoint} {n s : ℕ} (pass : lawOK E n s = true) (k : ℕ) :
    (if k = 0 then meshPoint n s 0 else 0) ≤ (shiftedZero k n s : ℝ)/10^8 := by
  cases k with
  | zero =>
    have h := (law_probs pass 0 (by decide)).2
    change meshPoint n s 0 ≤ ((probs n s).h0:ℝ)/10^8
    change (100000000:ℝ)*meshPoint n s 0 ≤ ((probs n s).h0:ℝ) at h
    linarith
  | succ k =>
    change (0:ℝ) ≤ ((0:ℕ):ℝ)/10^8
    norm_num

def meshBox (E : Endpoint) (n s k l h j t : ℕ) :=
  leafBox E k (100*k+s) (shiftedZero k n s) (probs n s) l h j t

def meshPay (B : IntBox) (u : ℝ) := affL u B.reals.t0 B.reals.t1 / 10^8

def meshMean (k s : ℕ) (d q₂ q₃ : ℝ) := 1 - d + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100

def meshExit (k s : ℕ) (q₂ q₃ : ℝ) := max 2 (1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100)

def meshForm (B : IntBox) (u p M d q₂ q₃ : ℝ) (z : Fin 8 → ℝ) :=
  ∑ a, ∑ b, z a * z b * boxEntry p M d q₂ q₃ (meshPay B u) (B.A / (10^8:ℝ))
    (fun i j k => B.entry a b i j k / 10^8)

/-- The arithmetic side conditions and the choice of the accepted box
are uniform in the nonnegative weight vector. -/
theorem mesh_sound {E : Endpoint} {n s k : ℕ}
    (hmin : E.pmin = 200) (hmax : E.pmax = 400)
    (pass : lawOK E n s = true) {d q₂ q₃ : ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 4) :
    ∃ (l h j t : ℕ) (u : ℝ), Contains (100*k+s) (100*(q₂+q₃)) (100*d) l h j t ∧
      (0 ≤ u ∧ u ≤ 1) ∧ affL u l h = 100*(q₂+q₃) ∧
      ∀ z : Fin 8 → ℝ, (∀ i, 0 ≤ z i) →
        let B := meshBox E n s k l h j t
        (B.margin : ℝ) / 10^8 * (∑ i, z i)^2 ≤
          meshForm B u (meshExit k s q₂ q₃) (meshMean k s d q₂ q₃) d q₂ q₃ z := by
  have hv : 100*k+s ≤ 300 := by
    have : ((100*k+s:ℕ):ℝ) ≤ 300 := by linarith
    exact_mod_cast this
  obtain ⟨l,h,j,t,cov,accepted⟩ := law_leaf (k:=k) (w:=100*(q₂+q₃)) (d:=100*d)
    hmin hmax pass hv (by linarith) (by linarith) (by linarith)
    (by linarith [hd.1]) (by linarith [hd.2])
  obtain ⟨δ,u,α,hδ,hu,hα,hwu,hD,hM,hP,hY,hZ⟩ :=
    coordinates (p:=probs n s) (A:=shiftedZero k n s) (k:=k) hmin h₃ h₃₂ h₂ cov
  refine ⟨l,h,j,t,u,cov,hu,hwu,?_⟩
  intro z hz B
  have hle : j ≤ t := by exact_mod_cast cov.dlo.trans cov.dhi
  have hA := shiftedZero_le k n (by omega : s ≤ 300)
  have ok : B.Valid :=
    IntBox.valid_inputs hA (cov.piece.1.trans cov.piece.2.1) cov.piece.2.1
      (hle.trans cov.upper) cov.upper
  have hp : IntBox.allPass B.array = true := IntBox.pass_of_trial accepted
  have lb := B.realForm_ge ok hp z hz hδ hu hα
  change (B.margin:ℝ) / 10^8 * (∑ i,z i)^2 ≤ B.realForm z δ u α at lb
  change affL δ B.reals.dl B.reals.dh / 100 = d at hD
  change (affL u B.reals.m0 B.reals.m1 - affL δ B.reals.dl B.reals.dh)/100 =
    meshMean k s d q₂ q₃ at hM
  change affL u B.reals.p0 B.reals.p1 / 100 = meshExit k s q₂ q₃ at hP
  change YL B.reals α u / 200 = q₂ at hY
  change ZL B.reals α u / 200 = q₃ at hZ
  simp only [IntBox.realForm,hP,hM,hD,hY,hZ] at lb
  exact lb

end Reservations.Exterior.CertKernel
