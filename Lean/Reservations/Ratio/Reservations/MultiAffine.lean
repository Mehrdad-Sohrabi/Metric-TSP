import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Binary arguments and control classes (Draft lines 1396–1402)

"Use separate binary arguments for `M` and the trial law in `d`, for `p, M, q₂, q₃` in `t` ...
Average over assignments with each specified number of ones. This represents the polynomial by
taking independent binary arguments with the given means. Thus the matrix at an interior point is
a convex combination of the control matrices."

* `AffineIn G`: `G` is affine in each coordinate separately (multi-affine).
* `expand`: a multi-affine `G` is the average of its vertex values under independent binary
  arguments with means `xᵢ`: `G x = ∑_ε ∏ᵢ wt (xᵢ, εᵢ) · G(vert ε)`.
* `nonneg_of_classes`: if the vertex weights depend only on a class `c ε` (e.g. the numbers of ones
  in groups of arguments set to a common value) through nonnegative class weights, then `G x ≥ 0`
  as soon as every class sum of vertex values is nonnegative. Applied to `z ↦ zᵀ G(x) z` for each
  fixed `z ≥ 0`, nonnegative class sums are what copositive control matrices provide.
-/

namespace Reservations.Exterior.MultiAffine
open Finset

/-- The weight of a binary argument with mean `x`. -/
def wt (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

/-- The vertex of the unit cube with coordinates `ε`. -/
def vert {n : ℕ} (ε : Fin n → Bool) : Fin n → ℝ := fun i => if ε i then 1 else 0

/-- Affine in each coordinate separately. -/
def AffineIn {n : ℕ} (G : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (i : Fin n) (x : Fin n → ℝ),
    G x = (1 - x i) * G (Function.update x i 0) + x i * G (Function.update x i 1)

theorem wt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (b : Bool) : 0 ≤ wt x b := by
  cases b <;> simp [wt] <;> linarith

theorem affineIn_cons {n : ℕ} {G : (Fin (n+1) → ℝ) → ℝ} (hG : AffineIn G) (v : ℝ) :
    AffineIn (fun y : Fin n → ℝ => G (Fin.cons v y)) := by
  intro i y
  have h := hG i.succ (Fin.cons v y)
  simp only [Fin.cons_succ] at h
  show G (Fin.cons v y) = (1 - y i) * G (Fin.cons v (Function.update y i 0)) +
    y i * G (Fin.cons v (Function.update y i 1))
  rw [Fin.cons_update, Fin.cons_update]
  exact h

theorem vert_cons {n : ℕ} (b : Bool) (ε : Fin n → Bool) :
    vert (Fin.cons b ε : Fin (n+1) → Bool) = Fin.cons (if b then (1:ℝ) else 0) (vert ε) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [vert]
  · simp [vert]

/-- Multi-affine functions are averages of their vertex values. -/
theorem expand : ∀ (n : ℕ) (G : (Fin n → ℝ) → ℝ), AffineIn G → ∀ x : Fin n → ℝ,
    G x = ∑ ε : Fin n → Bool, (∏ i, wt (x i) (ε i)) * G (vert ε)
  | 0, G, _, x => by
    rw [Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
    congr 1
    funext i; exact i.elim0
  | n+1, G, hG, x => by
    have h0 := hG 0 x
    have e0 : ∀ v : ℝ, Function.update x 0 v = Fin.cons v (Fin.tail x) := fun v => by
      conv_lhs => rw [← Fin.cons_self_tail x]
      rw [Fin.update_cons_zero]
    rw [e0, e0] at h0
    rw [h0, expand n _ (affineIn_cons hG 0) (Fin.tail x),
      expand n _ (affineIn_cons hG 1) (Fin.tail x)]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fintype.sum_bool, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, vert_cons, wt, Fin.tail]
    simp only [ite_true, ite_false, Bool.false_eq_true, mul_sum]
    rw [add_comm]
    congr 1 <;> refine sum_congr rfl fun ε _ => by ring

/-- Nonnegative class sums of vertex values give nonnegativity at every interior point. -/
theorem nonneg_of_classes {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : (Fin n → ℝ) → ℝ) (hG : AffineIn G) (c : (Fin n → Bool) → κ) (W : κ → ℝ)
    (x : Fin n → ℝ) (hW : ∀ ε, ∏ i, wt (x i) (ε i) = W (c ε)) (hWnn : ∀ k, 0 ≤ W k)
    (hcls : ∀ k, 0 ≤ ∑ ε ∈ univ.filter (fun ε => c ε = k), G (vert ε)) : 0 ≤ G x := by
  rw [expand n G hG x]
  simp only [hW]
  rw [← sum_fiberwise univ c (fun ε => W (c ε) * G (vert ε))]
  refine sum_nonneg fun k _ => ?_
  have : ∑ ε ∈ univ.filter (fun ε => c ε = k), W (c ε) * G (vert ε) =
      W k * ∑ ε ∈ univ.filter (fun ε => c ε = k), G (vert ε) := by
    rw [mul_sum]
    exact sum_congr rfl fun ε hε => by rw [(mem_filter.mp hε).2]
  rw [this]
  exact mul_nonneg (hWnn k) (hcls k)

end Reservations.Exterior.MultiAffine
