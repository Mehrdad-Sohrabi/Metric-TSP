import Reservations.HtestCompose

/-!
# The penalty from the excess is sound at the reduced exit mean (item 1 of the β question)

The draft takes `β = 0.530 + 0.160·max(0, p − 3)` in the nonmixed test; the formalization uses the
stage penalty of the excess `E`: `0.53` (ordinary, `E ≤ 1`) or `thirdBeta E = 0.53 + 0.16 (E − 1)`
(last). The bridge:

* `Trees.attachment_interval` (already in `ws`): `exitMean ≤ 2 + E` for a max-entropy limit, a
  nonempty region and `E < 2`. With `p₀ ≤ p = exitMean` this gives `p₀ − 2 ≤ E`.
* `penalty_nonmixed_ge`: then `0.53 + 0.16·max(0, p₀ − 3) ≤ (nonmixed E).penalty E`.
* `plain_payment_anti`: every nonmixed table price is antitone in `β` (only `psi = 0.999999 − βb`
  depends on `β`, and the kink price does not).
* `price_eq`: the dense-test price is the table price at the stage penalty;
  `test_beta`: so the matrix test at the actual price is at least the test at the price with
  `β = 0.53 + 0.16·max(0, p₀ − 3)` — the draft's choice — for any `p₀ ≤ exitMean`.
-/

noncomputable section

namespace Reservations.Exterior.Score

theorem plain_fields (b lam ρ β : ℝ) :
    (plainPlan b lam ρ β).β = β ∧ (plainPlan b lam ρ β).γ = (plainPlan b lam ρ 0).γ ∧
      (plainPlan b lam ρ β).t = (plainPlan b lam ρ 0).t ∧
      (plainPlan b lam ρ β).w = (plainPlan b lam ρ 0).w := by
  unfold plainPlan
  split_ifs <;> simp [rampRow, flatRow, plainRow, lastRow]

/-- The nonmixed table price is antitone in `β`. -/
theorem plain_payment_anti {b lam ρ β β' r : ℝ} (hb : 0 ≤ b) (hr : r ≤ 1) (hβ : β ≤ β') :
    Single.payment ((plainPlan b lam ρ β').S b) ((plainPlan b lam ρ β').K b)
        (plainPlan b lam ρ β').t r ≤
      Single.payment ((plainPlan b lam ρ β).S b) ((plainPlan b lam ρ β).K b)
        (plainPlan b lam ρ β).t r := by
  obtain ⟨e1, e2, e3, e4⟩ := plain_fields b lam ρ β
  obtain ⟨f1, f2, f3, f4⟩ := plain_fields b lam ρ β'
  unfold Single.payment Tariff.S Tariff.K upperSlope firstSlope psi
  rw [e1, e2, e3, e4, f1, f2, f3, f4]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ) hb) (sub_nonneg.mpr hr)]

end Reservations.Exterior.Score

namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical

/-- The draft's penalty at the reduced exit mean. -/
def betaP (p₀ : ℝ) : ℝ := 0.53 + 0.16 * max 0 (p₀ - 3)

theorem penalty_nonmixed_ge {E p₀ : ℝ} (hE : p₀ - 2 ≤ E) :
    betaP p₀ ≤ (nonmixed E).penalty E := by
  unfold betaP nonmixed
  split_ifs with h
  · simp only [penalty]
    have : max 0 (p₀ - 3) = 0 := max_eq_left (by linarith)
    rw [this]; norm_num
  · simp only [penalty, thirdBeta]
    have : max 0 (p₀ - 3) ≤ E - 1 := max_le (by linarith) (by linarith)
    linarith

/-- The nonmixed table price at penalty `β`, mass `z` and endpoint `r`. -/
def plainPrice (β z r : ℝ) : ℝ :=
  Single.payment ((plainPlan z Λ ρ β).S z) ((plainPlan z Λ ρ β).K z) (plainPlan z Λ ρ β).t r

variable {n : ℕ} {x : Vec (n+1)}

/-- The dense-test price of a nonmixed stage is the table price at the stage penalty. -/
theorem price_eq (E e : ℝ) (Q V : Shore (n+1)) (r : ℝ) :
    Single.payment (firstPrice (nonmixed e) E x Q V) (kinkPrice (nonmixed e) E x Q V)
        (breakAt (nonmixed e) E x Q V) r =
      plainPrice ((nonmixed e).penalty E) (mass x Q V) r := by
  have hmix : (nonmixed e).mix = false := by
    unfold nonmixed; split_ifs <;> rfl
  unfold plainPrice firstPrice kinkPrice breakAt menu
  rw [hmix]
  simp only [Bool.false_eq_true, ite_false]

/-- **The β bridge.** For a max-entropy limit, a nonempty region with `E < 2` and any
`p₀ ≤ exitMean`, the matrix test at the actual price dominates the test at the price with the
draft's `β = 0.53 + 0.16·max(0, p₀ − 3)`. -/
theorem test_beta (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) {P : Finset (Fin n)} (hP : P.Nonempty) (he : excess x P < 2)
    {p₀ : ℝ} (hp₀ : p₀ ≤ exitMean x μ P) (Q V : Shore (n+1)) {r : ℝ} (hr : r ≤ 1)
    (hz : 0 ≤ mass x Q V) {P' d q2 q3 b R c M a : ℝ} {py : Fin 6 → ℝ} (hM : 0 ≤ M)
    (z : Fin 8 → ℝ) :
    BinomialLaw.test P' (plainPrice (betaP p₀) (mass x Q V) r) d q2 q3 py b r R c M a z ≤
      BinomialLaw.test P'
        (Single.payment (firstPrice (nonmixed (excess x P)) (excess x P) x Q V)
          (kinkPrice (nonmixed (excess x P)) (excess x P) x Q V)
          (breakAt (nonmixed (excess x P)) (excess x P) x Q V) r)
        d q2 q3 py b r R c M a z := by
  have hE : p₀ - 2 ≤ excess x P := by
    have := (attachment_interval hx μ hμ P hP he).2
    linarith
  rw [price_eq]
  have hH : plainPrice ((nonmixed (excess x P)).penalty (excess x P)) (mass x Q V) r ≤
      plainPrice (betaP p₀) (mass x Q V) r :=
    plain_payment_anti (lam := Λ) (ρ := ρ) hz hr (penalty_nonmixed_ge hE)
  unfold BinomialLaw.test
  have := mul_le_mul_of_nonneg_left hH hM
  have hT := sq_nonneg (∑ j, z j)
  nlinarith [mul_le_mul_of_nonneg_right this hT]

end Reservations.Exterior.Controls.Region.Stage
