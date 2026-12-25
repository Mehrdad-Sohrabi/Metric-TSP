import Reservations.CertClass
import Reservations.MultiAffine
import Mathlib.Tactic.FinCases

/-!
# The binary-argument lift of one box (step 3 of the soundness chain, algebraic part)

Draft lines 1373–1379: "Use separate binary arguments for `M` and the trial law in `d`, for
`p, M, q₂, q₃` in `t` (assign `Hᵢ` the argument of `p`), and for `q₂, q₃` in `a`. Average over
assignments with each specified number of ones. This represents the polynomial by taking
independent binary arguments with the given means. Thus the matrix at an interior point is a
convex combination of the control matrices."

`vtxL B E x` is the vertex value `vtxR` (`CertClass`) with every binary selection replaced by
the affine interpolation `affL` in a real argument `x k` (bilinear for `q₂, q₃`, which use a
`w`-argument and an `a`-argument): `x 0` (`d` in `M`), `x 1` (`d` in the trial law), `x 2`
(`p` and the price), `x 3` (`M` along `w`), `x 4`, `x 5` (`q₂`, `q₃` along `w`), `x 6`, `x 7`
(`q₂`, `q₃` along `a`).

* `vtxL_affine`: `vtxL B E` is affine in each argument (`MultiAffine.AffineIn`).
* `vtxL_vert`: at a vertex it is `vtxR`.
* `vtxL_diag`: at `liftDiag d t α = (d, d, t, t, t, t, α, α)` it is
  `Σ_{(I,T,A) ∈ liftK} wD(d,t,α,I,T,A) · clsR B E I T A`,
  `wD = d^I (1−d)^(2−I) t^T (1−t)^(4−T) α^A (1−α)^(2−A)` (`MultiAffine.expand`, then regrouping
  the 2⁸ vertices by their class `liftCls`, `clsR_filter`).
* `wD_csz_sum`, `wD_csz_sumK`: `Σ wD · csz = 1`, `csz I T A = C(2,I) C(4,T) C(2,A)` (the class
  sizes; the kernel divides the class sum of class `(I,T,A)` by `4·10¹⁰ · csz I T A`).
* `form_diag_ge`: for entry data `E a b` and weights `z`: if every class-sum form is at least
  `μ · csz · (Σ z)²`, the form of the lift at every diagonal point of the unit cube is at least
  `μ (Σ z)²` (the draft's convex combination of control matrices, with the margin);
  `form_diag_nonneg` is the case `μ = 0`.
* `boxEntry`, `vtxS_diag_scale`: at a diagonal point the lifted vertex value is
  `4·U⁵·S · boxEntry` (`U = 100`, `S = 10⁸`), where `boxEntry` is one entry of the draft's matrix
  `[p(1 − d(1−q₂)(1−q₃)P(Y=0)) − M H] − p M Σ_{outcomes} P(outcome)·E(outcome)` at the real
  parameters `p = p_U/U`, `M = (m_U − d_U)/U`, `d = d_U/U`, `q₂ = Y/2U`, `q₃ = Z/2U`, `H = t/S`,
  `P(Y=0) ≤ A/S`, `E/S` (`E e y v`, `e = true` meaning trial 1 failed, weight `d`).
* `form_box_ge`: the two combined: the draft's matrix form at the real parameters of a diagonal
  point is at least `μ/(4U⁵S) (Σ z)²`.
-/

namespace Reservations.Exterior.CertKernel
open Finset MultiAffine
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Affine interpolation. -/
def affL (s a b : ℝ) : ℝ := (1 - s) * a + s * b

/-- The lifted `q[u][t]` and `r[v][x]` (bilinear in the `a`- and `w`-arguments). -/
def YL (B : BoxR) (u t : ℝ) : ℝ :=
  affL u (affL t (B.Y false false) (B.Y false true)) (affL t (B.Y true false) (B.Y true true))
def ZL (B : BoxR) (v x : ℝ) : ℝ :=
  affL v (affL x (B.Z false false) (B.Z false true)) (affL x (B.Z true false) (B.Z true true))

/-- The lifted vertex value, in eight scalar arguments. -/
def vtxS (B : BoxR) (E : Bool → Bool → Bool → ℝ) (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : ℝ :=
  100 * (affL x2 B.p0 B.p1 *
      (4 * 100 ^ 3 * 10 ^ 8 - affL x1 B.dl B.dh *
        ((200 - YL B x6 x4) * (200 - ZL B x7 x5) * B.A))
    - (affL x3 B.m0 B.m1 - affL x0 B.dl B.dh) * affL x2 B.t0 B.t1 * (4 * 100 ^ 3))
  - affL x2 B.p0 B.p1 * (affL x3 B.m0 B.m1 - affL x0 B.dl B.dh) *
    ((100 - affL x1 B.dl B.dh) *
        ((200 - YL B x6 x4) * (200 - ZL B x7 x5) * E false false false
          + (200 - YL B x6 x4) * ZL B x7 x5 * E false false true
          + YL B x6 x4 * (200 - ZL B x7 x5) * E false true false
          + YL B x6 x4 * ZL B x7 x5 * E false true true)
      + affL x1 B.dl B.dh *
        ((200 - YL B x6 x4) * (200 - ZL B x7 x5) * E true false false
          + (200 - YL B x6 x4) * ZL B x7 x5 * E true false true
          + YL B x6 x4 * (200 - ZL B x7 x5) * E true true false
          + YL B x6 x4 * ZL B x7 x5 * E true true true))

/-- The lifted vertex value. -/
def vtxL (B : BoxR) (E : Bool → Bool → Bool → ℝ) (x : Fin 8 → ℝ) : ℝ :=
  vtxS B E (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

theorem liftUpd_ne {x : Fin 8 → ℝ} {k j : Fin 8} (h : j ≠ k) (v : ℝ) :
    Function.update x k v j = x j := Function.update_of_ne h v x

theorem liftUpd_eq (x : Fin 8 → ℝ) (k : Fin 8) (v : ℝ) : Function.update x k v k = v :=
  Function.update_self k v x

theorem vtxL_aff0 (B : BoxR) (E : Bool → Bool → Bool → ℝ) (x : Fin 8 → ℝ) :
    vtxL B E x = (1 - x 0) * vtxL B E (Function.update x 0 0) + x 0 * vtxL B E (Function.update x 0 1) := by
  simp only [vtxL]
  rw [liftUpd_eq, liftUpd_eq]
  simp only [liftUpd_ne (k := 0) (j := 1) (by decide), liftUpd_ne (k := 0) (j := 2) (by decide), liftUpd_ne (k := 0) (j := 3) (by decide), liftUpd_ne (k := 0) (j := 4) (by decide), liftUpd_ne (k := 0) (j := 5) (by decide), liftUpd_ne (k := 0) (j := 6) (by decide), liftUpd_ne (k := 0) (j := 7) (by decide)]
  simp only [vtxS]
  generalize affL (x 1) B.dl B.dh = dj
  generalize affL (x 2) B.p0 B.p1 = pl
  generalize affL (x 2) B.t0 B.t1 = tl
  generalize affL (x 3) B.m0 B.m1 = mh
  generalize YL B (x 6) (x 4) = Y
  generalize ZL B (x 7) (x 5) = Z
  simp only [affL]
  ring

theorem vtxL_aff1 (B : BoxR) (E : Bool → Bool → Bool → ℝ) (x : Fin 8 → ℝ) :
    vtxL B E x = (1 - x 1) * vtxL B E (Function.update x 1 0) + x 1 * vtxL B E (Function.update x 1 1) := by
  simp only [vtxL]
  rw [liftUpd_eq, liftUpd_eq]
  simp only [liftUpd_ne (k := 1) (j := 0) (by decide), liftUpd_ne (k := 1) (j := 2) (by decide), liftUpd_ne (k := 1) (j := 3) (by decide), liftUpd_ne (k := 1) (j := 4) (by decide), liftUpd_ne (k := 1) (j := 5) (by decide), liftUpd_ne (k := 1) (j := 6) (by decide), liftUpd_ne (k := 1) (j := 7) (by decide)]
  simp only [vtxS]
  generalize affL (x 0) B.dl B.dh = di
  generalize affL (x 2) B.p0 B.p1 = pl
  generalize affL (x 2) B.t0 B.t1 = tl
  generalize affL (x 3) B.m0 B.m1 = mh
  generalize YL B (x 6) (x 4) = Y
  generalize ZL B (x 7) (x 5) = Z
  simp only [affL]
  ring

theorem vtxL_aff2 (B : BoxR) (E : Bool → Bool → Bool → ℝ) (x : Fin 8 → ℝ) :
    vtxL B E x = (1 - x 2) * vtxL B E (Function.update x 2 0) + x 2 * vtxL B E (Function.update x 2 1) := by
  simp only [vtxL]
  rw [liftUpd_eq, liftUpd_eq]
  simp only [liftUpd_ne (k := 2) (j := 0) (by decide), liftUpd_ne (k := 2) (j := 1) (by decide), liftUpd_ne (k := 2) (j := 3) (by decide), liftUpd_ne (k := 2) (j := 4) (by decide), liftUpd_ne (k := 2) (j := 5) (by decide), liftUpd_ne (k := 2) (j := 6) (by decide), liftUpd_ne (k := 2) (j := 7) (by decide)]
  simp only [vtxS]
  generalize affL (x 0) B.dl B.dh = di
  generalize affL (x 1) B.dl B.dh = dj
  generalize affL (x 3) B.m0 B.m1 = mh
  generalize YL B (x 6) (x 4) = Y
  generalize ZL B (x 7) (x 5) = Z
  simp only [affL]
  ring

theorem vtxL_aff3 (B : BoxR) (E : Bool → Bool → Bool → ℝ) (x : Fin 8 → ℝ) :
    vtxL B E x = (1 - x 3) * vtxL B E (Function.update x 3 0) + x 3 * vtxL B E (Function.update x 3 1) := by
  simp only [vtxL]
  rw [liftUpd_eq, liftUpd_eq]
  simp only [liftUpd_ne (k := 3) (j := 0) (by decide), liftUpd_ne (k := 3) (j := 1) (by decide), liftUpd_ne (k := 3) (j := 2) (by decide), liftUpd_ne (k := 3) (j := 4) (by decide), liftUpd_ne (k := 3) (j := 5) (by decide), liftUpd_ne (k := 3) (j := 6) (by decide), liftUpd_ne (k := 3) (j := 7) (by decide)]
  simp only [vtxS]
  generalize affL (x 0) B.dl B.dh = di
  generalize affL (x 1) B.dl B.dh = dj
  generalize affL (x 2) B.p0 B.p1 = pl
  generalize affL (x 2) B.t0 B.t1 = tl
  generalize YL B (x 6) (x 4) = Y
  generalize ZL B (x 7) (x 5) = Z
  simp only [affL]
  ring

theorem vtxL_aff4 (B : BoxR) (E : Bool → Bool → Bool → ℝ) (x : Fin 8 → ℝ) :
    vtxL B E x = (1 - x 4) * vtxL B E (Function.update x 4 0) + x 4 * vtxL B E (Function.update x 4 1) := by
  simp only [vtxL]
  rw [liftUpd_eq, liftUpd_eq]
  simp only [liftUpd_ne (k := 4) (j := 0) (by decide), liftUpd_ne (k := 4) (j := 1) (by decide), liftUpd_ne (k := 4) (j := 2) (by decide), liftUpd_ne (k := 4) (j := 3) (by decide), liftUpd_ne (k := 4) (j := 5) (by decide), liftUpd_ne (k := 4) (j := 6) (by decide), liftUpd_ne (k := 4) (j := 7) (by decide)]
  simp only [vtxS]
  generalize affL (x 0) B.dl B.dh = di
  generalize affL (x 1) B.dl B.dh = dj
  generalize affL (x 2) B.p0 B.p1 = pl
  generalize affL (x 2) B.t0 B.t1 = tl
  generalize affL (x 3) B.m0 B.m1 = mh
  generalize ZL B (x 7) (x 5) = Z
  simp only [YL, affL]
  ring

theorem vtxL_aff5 (B : BoxR) (E : Bool → Bool → Bool → ℝ) (x : Fin 8 → ℝ) :
    vtxL B E x = (1 - x 5) * vtxL B E (Function.update x 5 0) + x 5 * vtxL B E (Function.update x 5 1) := by
  simp only [vtxL]
  rw [liftUpd_eq, liftUpd_eq]
  simp only [liftUpd_ne (k := 5) (j := 0) (by decide), liftUpd_ne (k := 5) (j := 1) (by decide), liftUpd_ne (k := 5) (j := 2) (by decide), liftUpd_ne (k := 5) (j := 3) (by decide), liftUpd_ne (k := 5) (j := 4) (by decide), liftUpd_ne (k := 5) (j := 6) (by decide), liftUpd_ne (k := 5) (j := 7) (by decide)]
  simp only [vtxS]
  generalize affL (x 0) B.dl B.dh = di
  generalize affL (x 1) B.dl B.dh = dj
  generalize affL (x 2) B.p0 B.p1 = pl
  generalize affL (x 2) B.t0 B.t1 = tl
  generalize affL (x 3) B.m0 B.m1 = mh
  generalize YL B (x 6) (x 4) = Y
  simp only [ZL, affL]
  ring

theorem vtxL_aff6 (B : BoxR) (E : Bool → Bool → Bool → ℝ) (x : Fin 8 → ℝ) :
    vtxL B E x = (1 - x 6) * vtxL B E (Function.update x 6 0) + x 6 * vtxL B E (Function.update x 6 1) := by
  simp only [vtxL]
  rw [liftUpd_eq, liftUpd_eq]
  simp only [liftUpd_ne (k := 6) (j := 0) (by decide), liftUpd_ne (k := 6) (j := 1) (by decide), liftUpd_ne (k := 6) (j := 2) (by decide), liftUpd_ne (k := 6) (j := 3) (by decide), liftUpd_ne (k := 6) (j := 4) (by decide), liftUpd_ne (k := 6) (j := 5) (by decide), liftUpd_ne (k := 6) (j := 7) (by decide)]
  simp only [vtxS]
  generalize affL (x 0) B.dl B.dh = di
  generalize affL (x 1) B.dl B.dh = dj
  generalize affL (x 2) B.p0 B.p1 = pl
  generalize affL (x 2) B.t0 B.t1 = tl
  generalize affL (x 3) B.m0 B.m1 = mh
  generalize ZL B (x 7) (x 5) = Z
  simp only [YL, affL]
  ring

theorem vtxL_aff7 (B : BoxR) (E : Bool → Bool → Bool → ℝ) (x : Fin 8 → ℝ) :
    vtxL B E x = (1 - x 7) * vtxL B E (Function.update x 7 0) + x 7 * vtxL B E (Function.update x 7 1) := by
  simp only [vtxL]
  rw [liftUpd_eq, liftUpd_eq]
  simp only [liftUpd_ne (k := 7) (j := 0) (by decide), liftUpd_ne (k := 7) (j := 1) (by decide), liftUpd_ne (k := 7) (j := 2) (by decide), liftUpd_ne (k := 7) (j := 3) (by decide), liftUpd_ne (k := 7) (j := 4) (by decide), liftUpd_ne (k := 7) (j := 5) (by decide), liftUpd_ne (k := 7) (j := 6) (by decide)]
  simp only [vtxS]
  generalize affL (x 0) B.dl B.dh = di
  generalize affL (x 1) B.dl B.dh = dj
  generalize affL (x 2) B.p0 B.p1 = pl
  generalize affL (x 2) B.t0 B.t1 = tl
  generalize affL (x 3) B.m0 B.m1 = mh
  generalize YL B (x 6) (x 4) = Y
  simp only [ZL, affL]
  ring

theorem vtxL_affine (B : BoxR) (E : Bool → Bool → Bool → ℝ) : AffineIn (vtxL B E) := by
  intro k x
  fin_cases k
  · exact vtxL_aff0 B E x
  · exact vtxL_aff1 B E x
  · exact vtxL_aff2 B E x
  · exact vtxL_aff3 B E x
  · exact vtxL_aff4 B E x
  · exact vtxL_aff5 B E x
  · exact vtxL_aff6 B E x
  · exact vtxL_aff7 B E x


theorem affL_sel (b : Bool) (a c : ℝ) : affL (if b then 1 else 0) a c = if b then c else a := by
  cases b <;> simp [affL]

theorem liftSel2 (f : Bool → Bool → ℝ) (u t : Bool) :
    (if u then (if t then f true true else f true false)
      else (if t then f false true else f false false)) = f u t := by
  cases u <;> cases t <;> rfl

/-- At a vertex the lift is the vertex value. -/
theorem vtxL_vert (B : BoxR) (E : Bool → Bool → Bool → ℝ) (ε : Fin 8 → Bool) :
    vtxL B E (vert ε) = vtxR B E (ε 0) (ε 1) (ε 2) (ε 3) (ε 4) (ε 5) (ε 6) (ε 7) := by
  have hY : YL B (vert ε 6) (vert ε 4) = B.Y (ε 6) (ε 4) := by
    simp only [YL, vert, affL_sel]; exact liftSel2 B.Y _ _
  have hZ : ZL B (vert ε 7) (vert ε 5) = B.Z (ε 7) (ε 5) := by
    simp only [ZL, vert, affL_sel]; exact liftSel2 B.Z _ _
  simp only [vtxL, vtxS, hY, hZ]
  simp only [vert, affL_sel, vtxR, valsR, ppR, dS, pS, mS, tS]

/-- The weight of one vertex of class `(I, T, A)` at the diagonal point. -/
def wD (d t α : ℝ) (I T A : ℕ) : ℝ :=
  d ^ I * (1 - d) ^ (2 - I) * t ^ T * (1 - t) ^ (4 - T) * α ^ A * (1 - α) ^ (2 - A)

/-- The class sizes `C(2, I) C(4, T) C(2, A)`. -/
def csz (I T A : ℕ) : ℝ := (Nat.choose 2 I : ℝ) * (Nat.choose 4 T : ℝ) * (Nat.choose 2 A : ℝ)

/-- The diagonal point `(d, d, t, t, t, t, α, α)`. -/
def liftDiag (d t α : ℝ) : Fin 8 → ℝ := ![d, d, t, t, t, t, α, α]

theorem liftSum_cons {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    ∑ ε, f ε = ∑ b : Bool, ∑ ε : Fin n → Bool, f (Fin.cons b ε) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Sums over the 2⁸ vertices as nested sums. -/
theorem liftSum8 (f : (Fin 8 → Bool) → ℝ) :
    ∑ ε, f ε = ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, ∑ h : Bool, ∑ t : Bool, ∑ x : Bool,
      ∑ u : Bool, ∑ v : Bool, f ![i, j, l, h, t, x, u, v] := by
  simp only [liftSum_cons, Fintype.sum_unique]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun h _ => sum_congr rfl fun t _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  congr 1

theorem liftWt2 (s : ℝ) (i j : Bool) :
    wt s i * wt s j = s ^ (bN i + bN j) * (1 - s) ^ (2 - (bN i + bN j)) := by
  cases i <;> cases j <;> simp only [wt, bN, Bool.false_eq_true, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceSub] <;> ring

theorem liftWt4 (s : ℝ) (l h t x : Bool) :
    wt s l * wt s h * wt s t * wt s x =
      s ^ (bN l + bN h + bN t + bN x) * (1 - s) ^ (4 - (bN l + bN h + bN t + bN x)) := by
  cases l <;> cases h <;> cases t <;> cases x <;> simp only [wt, bN, Bool.false_eq_true,
    ↓reduceIte, Nat.reduceAdd, Nat.reduceSub] <;> ring

/-- The class `(I, T, A)` of a vertex. -/
def liftCls (ε : Fin 8 → Bool) : ℕ × ℕ × ℕ :=
  (bN (ε 0) + bN (ε 1), bN (ε 2) + bN (ε 3) + bN (ε 4) + bN (ε 5), bN (ε 6) + bN (ε 7))

/-- The index set of the 45 classes. -/
def liftK : Finset (ℕ × ℕ × ℕ) := range 3 ×ˢ (range 5 ×ˢ range 3)

theorem liftProd_wt (d t α : ℝ) (ε : Fin 8 → Bool) :
    ∏ k, wt (liftDiag d t α k) (ε k) =
      wD d t α (liftCls ε).1 (liftCls ε).2.1 (liftCls ε).2.2 := by
  rw [Fin.prod_univ_eight]
  show wt d (ε 0) * wt d (ε 1) * wt t (ε 2) * wt t (ε 3) * wt t (ε 4) * wt t (ε 5) *
    wt α (ε 6) * wt α (ε 7) = _
  calc wt d (ε 0) * wt d (ε 1) * wt t (ε 2) * wt t (ε 3) * wt t (ε 4) * wt t (ε 5) *
        wt α (ε 6) * wt α (ε 7)
      = (wt d (ε 0) * wt d (ε 1)) * (wt t (ε 2) * wt t (ε 3) * wt t (ε 4) * wt t (ε 5)) *
          (wt α (ε 6) * wt α (ε 7)) := by ring
    _ = _ := by rw [liftWt2, liftWt4, liftWt2]; simp only [wD, liftCls]; ring

theorem bN_le (b : Bool) : bN b ≤ 1 := by cases b <;> simp [bN]

theorem liftCls_mem (ε : Fin 8 → Bool) : liftCls ε ∈ liftK := by
  have h0 := bN_le (ε 0); have h1 := bN_le (ε 1); have h2 := bN_le (ε 2)
  have h3 := bN_le (ε 3); have h4 := bN_le (ε 4); have h5 := bN_le (ε 5)
  have h6 := bN_le (ε 6); have h7 := bN_le (ε 7)
  simp only [liftK, liftCls, mem_product, mem_range]
  omega

/-- A class sum as a sum over the vertices of the class. -/
theorem clsR_filter (B : BoxR) (E : Bool → Bool → Bool → ℝ) (I T A : ℕ) :
    clsR B E I T A = ∑ ε ∈ univ.filter (fun ε => liftCls ε = (I, T, A)),
      vtxR B E (ε 0) (ε 1) (ε 2) (ε 3) (ε 4) (ε 5) (ε 6) (ε 7) := by
  rw [Finset.sum_filter, liftSum8]
  unfold clsR
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun h _ => sum_congr rfl fun t _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  exact if_congr (by simp only [liftCls, Prod.mk.injEq]; exact Iff.rfl) rfl rfl

/-- **The lift at a diagonal point is the weighted sum of the class sums.** -/
theorem vtxL_diag (B : BoxR) (E : Bool → Bool → Bool → ℝ) (d t α : ℝ) :
    vtxL B E (liftDiag d t α) = ∑ κ ∈ liftK,
      wD d t α κ.1 κ.2.1 κ.2.2 * clsR B E κ.1 κ.2.1 κ.2.2 := by
  rw [expand 8 (vtxL B E) (vtxL_affine B E)]
  simp only [liftProd_wt, vtxL_vert]
  simp only [clsR_filter, mul_sum]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := liftK) (g := liftCls)
    (fun ε _ => liftCls_mem ε)]
  refine sum_congr rfl fun κ _ => sum_congr rfl fun ε hε => ?_
  rw [(mem_filter.mp hε).2]

theorem wD_nonneg {d t α : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1)
    (I T A : ℕ) : 0 ≤ wD d t α I T A := by
  unfold wD
  have := hd.1; have := ht.1; have := hα.1
  have h1 : 0 ≤ 1 - d := by linarith [hd.2]
  have h2 : 0 ≤ 1 - t := by linarith [ht.2]
  have h3 : 0 ≤ 1 - α := by linarith [hα.2]
  positivity

/-- The class weights times the class sizes sum to one (binomial theorem). -/
theorem wD_csz_sum (d t α : ℝ) :
    ∑ I ∈ range 3, ∑ T ∈ range 5, ∑ A ∈ range 3, wD d t α I T A * csz I T A = 1 := by
  simp only [wD, csz, sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]
  ring

theorem wD_csz_sumK (d t α : ℝ) :
    ∑ κ ∈ liftK, wD d t α κ.1 κ.2.1 κ.2.2 * csz κ.1 κ.2.1 κ.2.2 = 1 := by
  rw [liftK, Finset.sum_product, ← wD_csz_sum d t α]
  exact sum_congr rfl fun I _ => by rw [Finset.sum_product]

theorem liftSwap (F : Fin 8 → Fin 8 → ℕ × ℕ × ℕ → ℝ) (K : Finset (ℕ × ℕ × ℕ)) :
    ∑ a, ∑ b, ∑ κ ∈ K, F a b κ = ∑ κ ∈ K, ∑ a, ∑ b, F a b κ := by
  calc ∑ a, ∑ b, ∑ κ ∈ K, F a b κ = ∑ a, ∑ κ ∈ K, ∑ b, F a b κ :=
        sum_congr rfl fun a _ => sum_comm
    _ = ∑ κ ∈ K, ∑ a, ∑ b, F a b κ := sum_comm

/-- **Interior points from class sums, with a margin.** For entry data `E a b` and weights `z`:
if every class-sum form is at least `μ · csz · (Σ z)²`, the form of the lift at every diagonal
point of the unit cube is at least `μ (Σ z)²`. -/
theorem form_diag_ge (B : BoxR) (E : Fin 8 → Fin 8 → Bool → Bool → Bool → ℝ) (z : Fin 8 → ℝ)
    (μ : ℝ) {d t α : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1)
    (hcls : ∀ I T A, I < 3 → T < 5 → A < 3 →
      μ * csz I T A * (∑ a, z a) ^ 2 ≤ ∑ a, ∑ b, z a * z b * clsR B (E a b) I T A) :
    μ * (∑ a, z a) ^ 2 ≤ ∑ a, ∑ b, z a * z b * vtxL B (E a b) (liftDiag d t α) := by
  have key : ∀ a b, z a * z b * vtxL B (E a b) (liftDiag d t α) =
      ∑ κ ∈ liftK, wD d t α κ.1 κ.2.1 κ.2.2 * (z a * z b * clsR B (E a b) κ.1 κ.2.1 κ.2.2) := by
    intro a b
    rw [vtxL_diag, mul_sum]
    exact sum_congr rfl fun κ _ => by ring
  simp only [key]
  rw [liftSwap (fun a b κ => wD d t α κ.1 κ.2.1 κ.2.2 * (z a * z b * clsR B (E a b) κ.1 κ.2.1 κ.2.2))
    liftK]
  calc μ * (∑ a, z a) ^ 2
      = ∑ κ ∈ liftK, wD d t α κ.1 κ.2.1 κ.2.2 * (μ * csz κ.1 κ.2.1 κ.2.2 * (∑ a, z a) ^ 2) := by
        rw [← mul_one (μ * (∑ a, z a) ^ 2), ← wD_csz_sumK d t α, mul_sum]
        exact sum_congr rfl fun κ _ => by ring
    _ ≤ ∑ κ ∈ liftK, ∑ a, ∑ b, wD d t α κ.1 κ.2.1 κ.2.2 *
          (z a * z b * clsR B (E a b) κ.1 κ.2.1 κ.2.2) := by
        refine sum_le_sum fun κ hκ => ?_
        have hm := mem_product.mp hκ
        have hm2 := mem_product.mp hm.2
        rw [show (∑ a, ∑ b, wD d t α κ.1 κ.2.1 κ.2.2 * (z a * z b * clsR B (E a b) κ.1 κ.2.1 κ.2.2))
            = wD d t α κ.1 κ.2.1 κ.2.2 * ∑ a, ∑ b, z a * z b * clsR B (E a b) κ.1 κ.2.1 κ.2.2 by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [mul_sum]]
        exact mul_le_mul_of_nonneg_left
          (hcls _ _ _ (mem_range.mp hm.1) (mem_range.mp hm2.1) (mem_range.mp hm2.2))
          (wD_nonneg hd ht hα _ _ _)

/-- The case without margin. -/
theorem form_diag_nonneg (B : BoxR) (E : Fin 8 → Fin 8 → Bool → Bool → Bool → ℝ) (z : Fin 8 → ℝ)
    {d t α : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1)
    (hcls : ∀ I T A, I < 3 → T < 5 → A < 3 →
      0 ≤ ∑ a, ∑ b, z a * z b * clsR B (E a b) I T A) :
    0 ≤ ∑ a, ∑ b, z a * z b * vtxL B (E a b) (liftDiag d t α) := by
  have h := form_diag_ge B E z 0 hd ht hα (fun I T A hI hT hA => by
    rw [zero_mul, zero_mul]; exact hcls I T A hI hT hA)
  rwa [zero_mul] at h

/-! ### The lifted vertex value at a diagonal point in real units -/

/-- One entry of the draft's matrix at real parameters: `[p(1 − d(1−q₂)(1−q₃)A) − M H]
− p M Σ_{e,y,v} P(e,y,v) E(e,y,v)`, with `e = true` meaning trial 1 failed (probability `d`). -/
def boxEntry (P M d q2 q3 H A : ℝ) (E : Bool → Bool → Bool → ℝ) : ℝ :=
  (P * (1 - d * (1 - q2) * (1 - q3) * A) - M * H)
    - P * M * ((1 - d) * ((1 - q2) * (1 - q3) * E false false false
          + (1 - q2) * q3 * E false false true + q2 * (1 - q3) * E false true false
          + q2 * q3 * E false true true)
      + d * ((1 - q2) * (1 - q3) * E true false false + (1 - q2) * q3 * E true false true
          + q2 * (1 - q3) * E true true false + q2 * q3 * E true true true))

/-- **Scaling.** At a diagonal point the lifted vertex value is `4·U⁵·S` times the entry at the
real parameters (`U = 100`, `S = 10⁸`). -/
theorem vtxS_diag_scale (B : BoxR) (E : Bool → Bool → Bool → ℝ) (d t α : ℝ) :
    vtxL B E (liftDiag d t α) = 4 * 100 ^ 5 * 10 ^ 8 *
      boxEntry (affL t B.p0 B.p1 / 100) ((affL t B.m0 B.m1 - affL d B.dl B.dh) / 100)
        (affL d B.dl B.dh / 100) (YL B α t / 200) (ZL B α t / 200) (affL t B.t0 B.t1 / 10 ^ 8)
        (B.A / 10 ^ 8) (fun e y v => E e y v / 10 ^ 8) := by
  show vtxS B E d d t t t t α α = _
  simp only [vtxS, boxEntry]
  ring

/-- **The box lift in real units.** If every class-sum form is at least `μ · csz · (Σ z)²`, the
draft's matrix form at the real parameters of every diagonal point is at least
`μ / (4 U⁵ S) · (Σ z)²`. -/
theorem form_box_ge (B : BoxR) (E : Fin 8 → Fin 8 → Bool → Bool → Bool → ℝ) (z : Fin 8 → ℝ)
    (μ : ℝ) {d t α : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (hα : 0 ≤ α ∧ α ≤ 1)
    (hcls : ∀ I T A, I < 3 → T < 5 → A < 3 →
      μ * csz I T A * (∑ a, z a) ^ 2 ≤ ∑ a, ∑ b, z a * z b * clsR B (E a b) I T A) :
    μ / (4 * 100 ^ 5 * 10 ^ 8) * (∑ a, z a) ^ 2 ≤ ∑ a, ∑ b, z a * z b *
      boxEntry (affL t B.p0 B.p1 / 100) ((affL t B.m0 B.m1 - affL d B.dl B.dh) / 100)
        (affL d B.dl B.dh / 100) (YL B α t / 200) (ZL B α t / 200) (affL t B.t0 B.t1 / 10 ^ 8)
        (B.A / 10 ^ 8) (fun e y v => E a b e y v / 10 ^ 8) := by
  have h := form_diag_ge B E z μ hd ht hα hcls
  have hs : ∑ a, ∑ b, z a * z b * vtxL B (E a b) (liftDiag d t α) = (4 * 100 ^ 5 * 10 ^ 8) *
      ∑ a, ∑ b, z a * z b *
      boxEntry (affL t B.p0 B.p1 / 100) ((affL t B.m0 B.m1 - affL d B.dl B.dh) / 100)
        (affL d B.dl B.dh / 100) (YL B α t / 200) (ZL B α t / 200) (affL t B.t0 B.t1 / 10 ^ 8)
        (B.A / 10 ^ 8) (fun e y v => E a b e y v / 10 ^ 8) := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [vtxS_diag_scale]
    ring
  rw [hs] at h
  have hc : (0:ℝ) < 4 * 100 ^ 5 * 10 ^ 8 := by norm_num
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  linarith

end Reservations.Exterior.CertKernel
