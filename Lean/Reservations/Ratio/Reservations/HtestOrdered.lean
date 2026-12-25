import Reservations.HtestCompose
import Reservations.TrialSwap

/-!
# The certificate may assume `q₂ ≥ q₃`

`htest_of_cert_ordered`: as `Compose.htest_of_cert`, with both endpoint certificates required
only at the ordered pair `(max q₂ q₃, min q₂ q₃)` (`BinomialLaw.test_of_ordered`). Together with
`RestLaw.test_of_binomial` (shifted binomial laws), `Compose.p0` (the exit mean replaced by
`p₀ = max(2, 1 + M − q₁)`), `BInterp` (table endpoints) and `BetaBridge.test_beta` (the penalty
`β(p₀)`), the remaining computer-assisted input is `CertAt` at ordered parameters.
-/

noncomputable section
namespace Reservations.Exterior.Compose
open Finset BinomialLaw

theorem htest_of_cert_ordered {p H H0 H1 d q2 q3 b b0 b1 r0 r1 R c M a l x : ℝ} {k m : ℕ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h2 : 0 ≤ q2 ∧ q2 ≤ 1) (h3 : 0 ≤ q3 ∧ q3 ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hb : b = (1 - l) * b0 + l * b1) (hH : H ≤ (1 - l) * H0 + l * H1) (hH0 : 0 ≤ H)
    (hp : 2 ≤ p) (hq1 : 1 + M - p ≤ 1 - d) (hM : M = (1 - d) + q2 + q3 + (k + m * x))
    (c0 : CertAt (p0 M (1 - d)) H0 d (max q2 q3) (min q2 q3) k m x b0 r0 R c M a)
    (c1 : CertAt (p0 M (1 - d)) H1 d (max q2 q3) (min q2 q3) k m x b1 r1 R c M a)
    (z : Fin 8 → ℝ) (hz : ∀ j, 0 ≤ z j) (hz1 : ∑ j, z j = 1) :
    0 ≤ test p H d q2 q3 (binLaw k m x) b ((1 - l) * r0 + l * r1) R c M a z := by
  refine test_of_ordered (fun z' hz' hz1' => ?_) z hz hz1
  have hmax : 0 ≤ max q2 q3 ∧ max q2 q3 ≤ 1 :=
    ⟨le_max_of_le_left h2.1, max_le h2.2 h3.2⟩
  have hmin : 0 ≤ min q2 q3 ∧ min q2 q3 ≤ 1 :=
    ⟨le_min h2.1 h3.1, min_le_of_left_le h2.2⟩
  have hM' : M = (1 - d) + max q2 q3 + min q2 q3 + (k + m * x) := by
    rw [hM]
    have := max_add_min q2 q3
    linarith
  exact htest_of_cert hd hmax hmin hx hl hl1 hr0 hr1 hb0 hb1 hb hH hH0 hp hq1 hM' c0 c1 z' hz' hz1'

end Reservations.Exterior.Compose
