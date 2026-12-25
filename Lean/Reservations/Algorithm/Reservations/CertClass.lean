import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.BigOperators

/-!
# Class sums of the binary-argument vertex values (step 2 of the soundness chain, part 2)

For one `(d, w)` box the draft's controls (`panels.cpp`, `CertKernel.ctrls`) are the class
averages of the values of the test at the 2⁸ vertices of its binary arguments
`ε = (i, j; l, h, t, x; u, v)`: `i, j` for `d` in `M` and in the trial law, `l, h, t, x` for
`p` (with the price), `M`, `q₂`, `q₃` along `w`, and `u, v` for `q₂, q₃` along `a`.
In units `U = 100`, `S = 10⁸`, one entry of the vertex value is (`vtxR`)

  `U·(p_l·pp − (m_h − d_i)·t_l·4U³) − p_l·(m_h − d_i)·vals`,

`pp = 4U³S − d_j·(2U − Y)(2U − Z)·A`, `vals = (U − d_j)·Σ(trial-1 success) + d_j·Σ(failure)` over
the four outcomes of trials 2, 3 weighted `(2U − Y)(2U − Z), (2U − Y)Z, Y(2U − Z), YZ`, with
`Y = q[u][t] = 2U q₂`, `Z = r[v][x] = 2U q₃` at the vertex. The class `(I, T, A)` collects the
vertices with `i + j = I`, `l + h + t + x = T`, `u + v = A` (`clsR`).

`cls_eq_conv`: for every class, `clsR` equals the convolution form computed by
`CertKernel.ctrls` (`convR`: `U·Σ PL·PPG − 4U⁴·Σ MT·CNT − Σ PM·VG` over `i + j = I`,
`L + T' = T`), for arbitrary real data. This is the regrouping step; the integer link (casts
of `ctrls`) and the identification of `vtxR` with the scaled test matrix are separate steps.
-/

namespace Reservations.Exterior.CertKernel
open Finset

/-- `0/1` value of a binary argument. -/
def bN (b : Bool) : ℕ := if b then 1 else 0

/-- Real data of one box (hundredths / `S`-units): `p, m` at the two `w`-ends, `d` at the two
`d`-ends, the prices `t` (with margin) at the two `p`-values, `A ≥ S·P(Y = 0)`, and
`Y u t = q[u][t]`, `Z v x = r[v][x]`. -/
structure BoxR where
  (p0 p1 m0 m1 dl dh t0 t1 A : ℝ) (Y Z : Bool → Bool → ℝ)

def dS (B : BoxR) (i : Bool) : ℝ := if i then B.dh else B.dl
def pS (B : BoxR) (l : Bool) : ℝ := if l then B.p1 else B.p0
def mS (B : BoxR) (h : Bool) : ℝ := if h then B.m1 else B.m0
def tS (B : BoxR) (l : Bool) : ℝ := if l then B.t1 else B.t0

/-- The law-averaged entry part at the vertex (`E d y v` = mean entry for trial outcomes). -/
def valsR (B : BoxR) (E : Bool → Bool → Bool → ℝ) (j t x u v : Bool) : ℝ :=
  (100 - dS B j) * ((200 - B.Y u t) * (200 - B.Z v x) * E false false false
      + (200 - B.Y u t) * B.Z v x * E false false true
      + B.Y u t * (200 - B.Z v x) * E false true false + B.Y u t * B.Z v x * E false true true)
    + dS B j * ((200 - B.Y u t) * (200 - B.Z v x) * E true false false
      + (200 - B.Y u t) * B.Z v x * E true false true
      + B.Y u t * (200 - B.Z v x) * E true true false + B.Y u t * B.Z v x * E true true true)

/-- `4U³S·(1 − d(1−q₂)(1−q₃)P(Y=0))` at the vertex. -/
def ppR (B : BoxR) (j t x u v : Bool) : ℝ :=
  4 * 100 ^ 3 * 10 ^ 8 - dS B j * ((200 - B.Y u t) * (200 - B.Z v x) * B.A)

/-- One entry of the vertex value. -/
def vtxR (B : BoxR) (E : Bool → Bool → Bool → ℝ) (i j l h t x u v : Bool) : ℝ :=
  100 * (pS B l * ppR B j t x u v - (mS B h - dS B i) * tS B l * (4 * 100 ^ 3))
    - pS B l * (mS B h - dS B i) * valsR B E j t x u v

/-- The class sum. -/
def clsR (B : BoxR) (E : Bool → Bool → Bool → ℝ) (I T A : ℕ) : ℝ :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, ∑ h : Bool, ∑ t : Bool, ∑ x : Bool, ∑ u : Bool, ∑ v : Bool,
    if bN i + bN j = I ∧ bN l + bN h + bN t + bN x = T ∧ bN u + bN v = A
    then vtxR B E i j l h t x u v else 0

def PMR (B : BoxR) (i : Bool) (L : ℕ) : ℝ :=
  ∑ l : Bool, ∑ h : Bool, if bN l + bN h = L then pS B l * (mS B h - dS B i) else 0
def MTR (B : BoxR) (i : Bool) (L : ℕ) : ℝ :=
  ∑ l : Bool, ∑ h : Bool, if bN l + bN h = L then (mS B h - dS B i) * tS B l else 0
def PLR (B : BoxR) (L : ℕ) : ℝ :=
  ∑ l : Bool, ∑ h : Bool, if bN l + bN h = L then pS B l else 0
def VGR (B : BoxR) (E : Bool → Bool → Bool → ℝ) (j : Bool) (T A : ℕ) : ℝ :=
  ∑ t : Bool, ∑ x : Bool, ∑ u : Bool, ∑ v : Bool,
    if bN t + bN x = T ∧ bN u + bN v = A then valsR B E j t x u v else 0
def PPGR (B : BoxR) (j : Bool) (T A : ℕ) : ℝ :=
  ∑ t : Bool, ∑ x : Bool, ∑ u : Bool, ∑ v : Bool,
    if bN t + bN x = T ∧ bN u + bN v = A then ppR B j t x u v else 0
def CNTR (T A : ℕ) : ℝ :=
  ∑ t : Bool, ∑ x : Bool, ∑ u : Bool, ∑ v : Bool, if bN t + bN x = T ∧ bN u + bN v = A then 1 else 0

/-- The convolution form of a class sum (as computed by `CertKernel.ctrls`). -/
def convR (B : BoxR) (E : Bool → Bool → Bool → ℝ) (I T A : ℕ) : ℝ :=
  ∑ i : Bool, ∑ j : Bool, if bN i + bN j = I then
    ∑ L ∈ range 3, ∑ T' ∈ range 3, if L + T' = T then
      100 * PLR B L * PPGR B j T' A - 4 * 100 ^ 4 * MTR B i L * CNTR T' A
        - PMR B i L * VGR B E j T' A
    else 0
  else 0

theorem cls_conv_000 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 0 0 = convR B E 0 0 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_001 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 0 1 = convR B E 0 0 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_002 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 0 2 = convR B E 0 0 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_010 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 1 0 = convR B E 0 1 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_011 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 1 1 = convR B E 0 1 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_012 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 1 2 = convR B E 0 1 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_020 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 2 0 = convR B E 0 2 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_021 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 2 1 = convR B E 0 2 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_022 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 2 2 = convR B E 0 2 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_030 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 3 0 = convR B E 0 3 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_031 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 3 1 = convR B E 0 3 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_032 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 3 2 = convR B E 0 3 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_040 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 4 0 = convR B E 0 4 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_041 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 4 1 = convR B E 0 4 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_042 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 0 4 2 = convR B E 0 4 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_100 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 0 0 = convR B E 1 0 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_101 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 0 1 = convR B E 1 0 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_102 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 0 2 = convR B E 1 0 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_110 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 1 0 = convR B E 1 1 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_111 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 1 1 = convR B E 1 1 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_112 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 1 2 = convR B E 1 1 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_120 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 2 0 = convR B E 1 2 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_121 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 2 1 = convR B E 1 2 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_122 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 2 2 = convR B E 1 2 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_130 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 3 0 = convR B E 1 3 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_131 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 3 1 = convR B E 1 3 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_132 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 3 2 = convR B E 1 3 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_140 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 4 0 = convR B E 1 4 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_141 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 4 1 = convR B E 1 4 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_142 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 1 4 2 = convR B E 1 4 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_200 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 0 0 = convR B E 2 0 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_201 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 0 1 = convR B E 2 0 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_202 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 0 2 = convR B E 2 0 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_210 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 1 0 = convR B E 2 1 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_211 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 1 1 = convR B E 2 1 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_212 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 1 2 = convR B E 2 1 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_220 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 2 0 = convR B E 2 2 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_221 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 2 1 = convR B E 2 2 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_222 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 2 2 = convR B E 2 2 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_230 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 3 0 = convR B E 2 3 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_231 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 3 1 = convR B E 2 3 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_232 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 3 2 = convR B E 2 3 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_240 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 4 0 = convR B E 2 4 0 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_241 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 4 1 = convR B E 2 4 1 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

theorem cls_conv_242 (B : BoxR) (E : Bool → Bool → Bool → ℝ) :
    clsR B E 2 4 2 = convR B E 2 4 2 := by
  simp only [clsR, convR, PMR, MTR, PLR, VGR, PPGR, CNTR, vtxR, Fintype.sum_bool, sum_range_succ,
    sum_range_zero, bN]
  norm_num
  ring

/-- **Regrouping.** Every class sum of vertex values is the convolution form of `ctrls`. -/
theorem cls_eq_conv (B : BoxR) (E : Bool → Bool → Bool → ℝ) (I T A : ℕ) (hI : I ≤ 2)
    (hT : T ≤ 4) (hA : A ≤ 2) : clsR B E I T A = convR B E I T A := by
  interval_cases I <;> interval_cases T <;> interval_cases A
  · exact cls_conv_000 B E
  · exact cls_conv_001 B E
  · exact cls_conv_002 B E
  · exact cls_conv_010 B E
  · exact cls_conv_011 B E
  · exact cls_conv_012 B E
  · exact cls_conv_020 B E
  · exact cls_conv_021 B E
  · exact cls_conv_022 B E
  · exact cls_conv_030 B E
  · exact cls_conv_031 B E
  · exact cls_conv_032 B E
  · exact cls_conv_040 B E
  · exact cls_conv_041 B E
  · exact cls_conv_042 B E
  · exact cls_conv_100 B E
  · exact cls_conv_101 B E
  · exact cls_conv_102 B E
  · exact cls_conv_110 B E
  · exact cls_conv_111 B E
  · exact cls_conv_112 B E
  · exact cls_conv_120 B E
  · exact cls_conv_121 B E
  · exact cls_conv_122 B E
  · exact cls_conv_130 B E
  · exact cls_conv_131 B E
  · exact cls_conv_132 B E
  · exact cls_conv_140 B E
  · exact cls_conv_141 B E
  · exact cls_conv_142 B E
  · exact cls_conv_200 B E
  · exact cls_conv_201 B E
  · exact cls_conv_202 B E
  · exact cls_conv_210 B E
  · exact cls_conv_211 B E
  · exact cls_conv_212 B E
  · exact cls_conv_220 B E
  · exact cls_conv_221 B E
  · exact cls_conv_222 B E
  · exact cls_conv_230 B E
  · exact cls_conv_231 B E
  · exact cls_conv_232 B E
  · exact cls_conv_240 B E
  · exact cls_conv_241 B E
  · exact cls_conv_242 B E

end Reservations.Exterior.CertKernel
