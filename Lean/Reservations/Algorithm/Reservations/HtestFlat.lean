import Reservations.HtestOrdered

/-!
# Flat table pieces: the certificate with the exact `d₂` (Draft lines 1321–1327)

The draft weakens `d₂` to `1/2` only "On `T = b/2`" (the ramp pieces). At a fixed endpoint `r = T`
the draft's certificate (`ext_panels.tables` with `ramp = False`) uses the exact
`d₂ = (1 − r²)/2`, i.e. `BinomialLaw.test`, not the weakened `BInterp.testW` of `CertAt`.

Numerically the weakened form fails at two fixed-`T` knots of the nonmixed table (original numerical checks):
at `(b, T, W, cap) = (.355, .20, .124, .40)`, `k = 0`, `m = 68`, `s = .96`, `q₁ = 1`, `q₂ = q₃ = .02`,
`z = (.5927, 0, 0, .4073, 0, 0, 0, 0)` the weakened test is `≈ −0.001553756156` while the exact test is
`≈ +0.005147762065`. The flat-piece argument therefore uses the exact test.

* `CertAtExact`: the exact test is nonnegative on the simplex.
* `htest_of_cert_flat`: the test at an interior point of a flat piece (fixed `r`) from `CertAtExact` at
  `p₀` and both endpoints (`Compose.test_of_endpoints_flat`).
* `htest_of_cert_flat_ordered`: the same with both certificates only at `(max q₂ q₃, min q₂ q₃)`.
-/

noncomputable section
namespace Reservations.Exterior.Compose
open Finset BinomialLaw

/-- The certificate with the exact pair charge `d₂ = (1 − r²)/2`. -/
def CertAtExact (P H d q2 q3 : ℝ) (k m : ℕ) (x b r R c M a : ℝ) : Prop :=
  ∀ z : Fin 8 → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j = 1 →
    0 ≤ test P H d q2 q3 (binLaw k m x) b r R c M a z

/-- One child, one shifted binomial law, a flat table piece (fixed `r`). -/
theorem htest_of_cert_flat {p H H0 H1 d q2 q3 b b0 b1 r R c M a l x : ℝ} {k m : ℕ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hb : b = (1 - l) * b0 + l * b1)
    (hH : H ≤ (1 - l) * H0 + l * H1) (hH0 : 0 ≤ H)
    (hp : 2 ≤ p) (hq1 : 1 + M - p ≤ 1 - d) (hM : M = (1 - d) + q2 + q3 + (k + m * x))
    (c0 : CertAtExact (p0 M (1 - d)) H0 d q2 q3 k m x b0 r R c M a)
    (c1 : CertAtExact (p0 M (1 - d)) H1 d q2 q3 k m x b1 r R c M a)
    (z : Fin 8 → ℝ) (hz : ∀ j, 0 ≤ z j) (hz1 : ∑ j, z j = 1) :
    0 ≤ test p H d q2 q3 (binLaw k m x) b r R c M a z := by
  have hM0 : 0 ≤ M := by
    rw [hM]
    have : (0:ℝ) ≤ k + m * x :=
      add_nonneg (Nat.cast_nonneg k) (mul_nonneg (Nat.cast_nonneg m) hx.1)
    linarith [hd.2, h2.1, h3.1]
  exact test_of_endpoints_flat hl hl1 hb hH hM0 (mul_nonneg hM0 hH0) (p0_pos _ _) (p0_le hp hq1)
    (c0 z hz hz1) (c1 z hz hz1)

/-- The flat-piece certificate may assume `q₂ ≥ q₃`. -/
theorem htest_of_cert_flat_ordered {p H H0 H1 d q2 q3 b b0 b1 r R c M a l x : ℝ} {k m : ℕ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hb : b = (1 - l) * b0 + l * b1)
    (hH : H ≤ (1 - l) * H0 + l * H1) (hH0 : 0 ≤ H)
    (hp : 2 ≤ p) (hq1 : 1 + M - p ≤ 1 - d) (hM : M = (1 - d) + q2 + q3 + (k + m * x))
    (c0 : CertAtExact (p0 M (1 - d)) H0 d (max q2 q3) (min q2 q3) k m x b0 r R c M a)
    (c1 : CertAtExact (p0 M (1 - d)) H1 d (max q2 q3) (min q2 q3) k m x b1 r R c M a)
    (z : Fin 8 → ℝ) (hz : ∀ j, 0 ≤ z j) (hz1 : ∑ j, z j = 1) :
    0 ≤ test p H d q2 q3 (binLaw k m x) b r R c M a z := by
  refine test_of_ordered (fun z' hz' hz1' => ?_) z hz hz1
  have hmax : 0 ≤ max q2 q3 ∧ max q2 q3 ≤ 1 :=
    ⟨le_max_of_le_left h2.1, max_le h2.2 h3.2⟩
  have hmin : 0 ≤ min q2 q3 ∧ min q2 q3 ≤ 1 :=
    ⟨le_min h2.1 h3.1, min_le_of_left_le h2.2⟩
  have hM' : M = (1 - d) + max q2 q3 + min q2 q3 + (k + m * x) := by
    rw [hM]
    have := max_add_min q2 q3
    linarith
  exact htest_of_cert_flat hd hmax hmin hx hl hl1 hb hH hH0 hp hq1 hM' c0 c1 z' hz' hz1'

end Reservations.Exterior.Compose
