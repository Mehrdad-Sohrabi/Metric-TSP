import Reservations.BinomialLaw

/-!
# Trials 2 and 3 may be numbered so that `q₂ ≥ q₃` (Draft: "numbered so `q₂ ≥ q₃`")

The eight-coordinate model is symmetric under exchanging trials 2 and 3: the weight map
`u = Bz = (z₁, z₂ + z₄/3, z₃ + z₄/3, z₄/3, …)` commutes with the swap of coordinates `1, 2`, the
charges and lengths only see the success pattern up to that swap, and the outcome probabilities
exchange `q₂, q₃`.

* `swapOut`: the swap of the second and third trial on outcomes (an involution).
* `u_swap`, `succ_swap`, `cnt_swap`, `ent_swap`, `pr_swap`, `form_swap`, `qf_swap`: equivariance.
* `test_swap`: `test … d q₃ q₂ … (z ∘ swap) = test … d q₂ q₃ … z`.
* `test_of_ordered`: the test for all `z` in the simplex at `(q₂, q₃)` follows from the test for
  all `z` in the simplex at the ordered pair `(max q₂ q₃, min q₂ q₃)`.

Hence a certificate for the eight-coordinate test may assume `q₂ ≥ q₃`.
-/

noncomputable section
namespace Reservations.Exterior.BinomialLaw
open Finset

/-- The swap of trials 2 and 3 on outcomes. -/
def swapOut : MatrixLaw.Out ≃ MatrixLaw.Out where
  toFun o := (o.1, o.2.2.1, o.2.1, o.2.2.2)
  invFun o := (o.1, o.2.2.1, o.2.1, o.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The swap of coordinates 1 and 2 (trials 2 and 3) on the eight coordinates. -/
def swapCoord : Equiv.Perm (Fin 8) := Equiv.swap 1 2

theorem u_swap (z : Fin 8 → ℝ) (j : Fin 8) :
    MatrixCorner.u (z ∘ swapCoord) j = MatrixCorner.u z (swapCoord j) := by
  fin_cases j <;> simp [MatrixCorner.u, swapCoord, Equiv.swap_apply_def]

theorem cnt_swap (o : MatrixLaw.Out) : MatrixLaw.cnt (swapOut o) = MatrixLaw.cnt o := by
  unfold MatrixLaw.cnt swapOut; simp only [Equiv.coe_fn_mk]; ring

theorem succ_swap (o : MatrixLaw.Out) (j : Fin 8) :
    MatrixLaw.succ (swapOut o) (swapCoord j) = MatrixLaw.succ o j := by
  fin_cases j <;> simp [MatrixLaw.succ, swapOut, swapCoord, Equiv.swap_apply_def]

theorem chg_swap (r R c M a : ℝ) (o : MatrixLaw.Out) (j k : Fin 8) :
    MatrixLaw.chg r R c M a (swapOut o) (swapCoord j) (swapCoord k) =
      MatrixLaw.chg r R c M a o j k := by
  unfold MatrixLaw.chg
  rw [cnt_swap, succ_swap, succ_swap]
  have h1 : (swapCoord j ≠ swapCoord k) ↔ (j ≠ k) := by simp
  have h2 : (swapCoord j = 7) ↔ (j = 7) := by
    rw [← Equiv.eq_symm_apply]
    have h7 : swapCoord.symm 7 = 7 := by decide
    rw [h7]
  simp only [h1, h2]

theorem len_swap (r : ℝ) (o : MatrixLaw.Out) (j : Fin 8) :
    MatrixLaw.len r (swapOut o) (swapCoord j) = MatrixLaw.len r o j := by
  unfold MatrixLaw.len; rw [cnt_swap, succ_swap]

theorem ent_swap (b r R c M a : ℝ) (o : MatrixLaw.Out) (j k : Fin 8) :
    MatrixLaw.ent b r R c M a (swapOut o) (swapCoord j) (swapCoord k) =
      MatrixLaw.ent b r R c M a o j k := by
  unfold MatrixLaw.ent; rw [chg_swap, len_swap, len_swap]

theorem pr_swap (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (o : MatrixLaw.Out) :
    MatrixLaw.pr d q3 q2 py (swapOut o) = MatrixLaw.pr d q2 q3 py o := by
  unfold MatrixLaw.pr swapOut; simp only [Equiv.coe_fn_mk]; ring

theorem form_swap (b r R c M a : ℝ) (o : MatrixLaw.Out) (z : Fin 8 → ℝ) :
    MatrixLaw.form b r R c M a (swapOut o) (z ∘ swapCoord) = MatrixLaw.form b r R c M a o z := by
  unfold MatrixLaw.form
  simp only [u_swap]
  rw [← Equiv.sum_comp swapCoord]
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp swapCoord]
  refine sum_congr rfl fun k _ => ?_
  rw [ent_swap]
  simp [swapCoord, Equiv.swap_apply_self]

theorem qf_swap (d q2 q3 : ℝ) (py : Fin 6 → ℝ) (b r R c M a : ℝ) (z : Fin 8 → ℝ) :
    MatrixLaw.qf d q3 q2 py b r R c M a (z ∘ swapCoord) = MatrixLaw.qf d q2 q3 py b r R c M a z := by
  unfold MatrixLaw.qf
  rw [← Equiv.sum_comp swapOut]
  exact sum_congr rfl fun o _ => by rw [pr_swap, form_swap]

theorem sum_swap (z : Fin 8 → ℝ) : ∑ j, (z ∘ swapCoord) j = ∑ j, z j :=
  Equiv.sum_comp swapCoord z

theorem test_swap (P H d q2 q3 : ℝ) (py : Fin 6 → ℝ) (b r R c M a : ℝ) (z : Fin 8 → ℝ) :
    test P H d q3 q2 py b r R c M a (z ∘ swapCoord) = test P H d q2 q3 py b r R c M a z := by
  unfold test
  rw [qf_swap, sum_swap]
  ring

/-- The test at `(q₂, q₃)` on the simplex follows from the test at the ordered pair. -/
theorem test_of_ordered {P H d q2 q3 : ℝ} {py : Fin 6 → ℝ} {b r R c M a : ℝ}
    (h : ∀ z : Fin 8 → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j = 1 →
      0 ≤ test P H d (max q2 q3) (min q2 q3) py b r R c M a z)
    (z : Fin 8 → ℝ) (hz : ∀ j, 0 ≤ z j) (hs : ∑ j, z j = 1) :
    0 ≤ test P H d q2 q3 py b r R c M a z := by
  rcases le_total q3 q2 with h23 | h23
  · have := h z hz hs
    rwa [max_eq_left h23, min_eq_right h23] at this
  · have hz' : ∀ j, 0 ≤ (z ∘ swapCoord) j := fun j => hz _
    have hs' : ∑ j, (z ∘ swapCoord) j = 1 := by rw [sum_swap]; exact hs
    have := h _ hz' hs'
    rw [max_eq_right h23, min_eq_left h23] at this
    have e := test_swap P H d q2 q3 py b r R c M a z
    rw [← e]
    -- `test … d q₃ q₂ … (z ∘ swap)` is the hypothesis at the ordered pair `(q₃, q₂)`
    exact this

end Reservations.Exterior.BinomialLaw
