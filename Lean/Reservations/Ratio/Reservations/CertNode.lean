import Reservations.CertMargin
import Reservations.CertCapped
import Reservations.CertTrialNodes

/-!
# From a checked Boolean node to the physical test

The true mean M in the charge coefficients may differ by up to one
hundredth from the sampled mean. The knot is flat or a ramp according
to its flag. An accepted node and the finite comparisons on its input
tables imply the full interpolating margin at the sampled parameters.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open PanelChart Finset
set_option maxHeartbeats 550000
set_option maxRecDepth 5000

theorem tableForm_eq (T : TB) (v : Knot) (k n s : ℕ)
    (d q₂ q₃ : ℝ) (z : Fin 8 → ℝ) {py : Fin 6 → ℝ}
    (rep : LawRep k (meshPoint n s) py) :
    let P := meshExit k s q₂ q₃
    let m := meshMean k s d q₂ q₃
    tableForm T v n s k d q₂ q₃ 0 z =
      (P * (1-d*(1-q₂)*(1-q₃)*py 0) - m*priceAt v P) * (∑ i,z i)^2 -
        P*m*bilinear z (tableMean T d q₂ q₃ py) := by
  intro P m
  let C := P * (1-d*(1-q₂)*(1-q₃)*py 0) - m*priceAt v P
  have he (a b : Fin 8) :
      z a * z b * boxEntry P m d q₂ q₃ (priceAt v P + 0)
        (if k = 0 then meshPoint n s 0 else 0) (T.weighted (meshPoint n s) k a b) =
        z a * z b * C - P*m*(z a * z b * tableMean T d q₂ q₃ py a b) := by
    have heq : boxEntry P m d q₂ q₃ (priceAt v P + 0)
        (if k = 0 then meshPoint n s 0 else 0) (T.weighted (meshPoint n s) k a b) =
        C - P*m*tableMean T d q₂ q₃ py a b := by
      rw [tableMean_eq rep, ← rep.at_zero,add_zero]
      rfl
    rw [heq]
    ring
  change (∑ a, ∑ b, z a * z b * boxEntry P m d q₂ q₃ (priceAt v P + 0)
    (if k = 0 then meshPoint n s 0 else 0) (T.weighted (meshPoint n s) k a b)) = _
  simp only [he,sum_sub_distrib]
  unfold bilinear
  congr 1
  · change (∑ a, ∑ b, z a * z b * C) = C * (∑ i,z i)^2
    simp only [← sum_mul, ← mul_sum, sq]
    ring
  · simp only [mul_sum]

def physicalTest (v : Knot) (M P m d q₂ q₃ : ℝ) (py : Fin 6 → ℝ) (z : Fin 8 → ℝ) :=
  (P * (1-d*(1-q₂)*(1-q₃)*py 0) - m*priceAt v P) * (∑ i,z i)^2 -
    P*m*bilinear z (average v M d q₂ q₃ py)

/-- The finite arithmetic obligations concerning an input header and its tables. -/
structure ValidInput (E : Endpoint) (v : Knot) : Prop where
  hdr : Header E v
  first : E.tab0.low = 0
  mass : 0 ≤ v.b
  cap : 0 ≤ v.a
  floor : ∀ T ∈ E.tab0 :: E.tabs, AtFloor v T

theorem physical_node {E : Endpoint} {v : Knot} {n s k : ℕ}
    (ok : ValidInput E v) (pass : lawOK E n s = true)
    {M d q₂ q₃ : ℝ} (hm : 0.8 ≤ M) (hclose : |meshMean k s d q₂ q₃ - M| ≤ 0.01)
    (hd : 0 ≤ d ∧ d ≤ 1) (h₃ : 0 ≤ q₃) (h₃₂ : q₃ ≤ q₂) (h₂ : q₂ ≤ 1)
    (hmaxM : 1 + q₂ + q₃ + ((100*k+s:ℕ):ℝ)/100 ≤ 4)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1) :
    0.002 ≤ physicalTest v M (meshExit k s q₂ q₃) (meshMean k s d q₂ q₃)
      d q₂ q₃ (nodeLaw k n s) z := by
  obtain ⟨T,ht,hfl,hform⟩ := dense_margin ok.hdr ok.first pass hm hclose hd h₃ h₃₂ h₂ hmaxM
  have h := hform z hz
  have rep := node_rep pass k
  rw [hz1, one_pow,mul_one,tableForm_eq T v k n s d q₂ q₃ z rep] at h
  have hle : bilinear z (average v M d q₂ q₃ (nodeLaw k n s)) ≤
      bilinear z (tableMean T d q₂ q₃ (nodeLaw k n s)) :=
    sum_le_sum (fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (average_upper (ok.floor T ht) ok.mass ok.cap hfl hd ⟨h₃.trans h₃₂,h₂⟩ ⟨h₃,h₃₂.trans h₂⟩
        rep.nonneg a b) (mul_nonneg (hz a) (hz b)))
  have hp : 0 ≤ meshExit k s q₂ q₃ := le_max_of_le_left (by norm_num)
  have hₘ : 0 ≤ meshMean k s d q₂ q₃ := by linarith only [hm,(abs_le.mp hclose).1]
  exact h.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hle (mul_nonneg hp hₘ)))

/-- The nonmixed grid checks only 99 trial indices, including zero for Poisson. -/
def NodeChecks (E : Endpoint) : Prop :=
  ∀ n, TrialNode n → ∀ s : Fin 301, (n = 0 ∨ s.val ≤ 100*n) → lawOK E n s.val = true

end Reservations.Exterior.CertKernel
