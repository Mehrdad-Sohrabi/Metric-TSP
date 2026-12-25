import Reservations.EightCoord
import Reservations.HitMatrix

/-!
# Assembling the per-child matrix input of `Single.endpoint_hit`

* `test_affine`, `affine_nonneg`: at a fixed endpoint `r` (a flat table row, `T` fixed) the test is
  exactly affine in `(b, H)`; no weakening of `d₂` is needed.
* `block_eq_avg`: with the draft's `Lⱼ = E ℓ(1 + N − Zⱼ)` and `D_jk = E d(2 + N − Zⱼ − Z_k)` for
  `j ≠ k` (`D_jj = 0`), `Single.block b h L D = E[hᵀ R h]` (`EightCoord.Rtr`).
* `matrix_input`: the per-child input
  `0 ≤ p·P(N>0) − M H − p M block` of `endpoint_hit` follows from the eight-coordinate test at
  finitely many weight vectors `z_σ` (`∑ z_σ = 1`), as soon as `block` is a convex combination of
  values `B_σ ≤ zσᵀ E[BᵀRB] zσ` — e.g. `B_σ = E_σ[hᵀRh]` for the laws of a prefix coupling, bounded
  by `EightCoord.avg_le_qf`.
-/

noncomputable section
namespace Reservations.Exterior.ChildMatrix
open Finset
open MatrixLaw (qf qC Elen qf_split)
open BinomialLaw (test)
open EightCoord (Rtr zeta)

/-- At a fixed endpoint `r` the test is affine in `(b, H)` (and only needs `H` convex). -/
theorem test_affine {P H H0 H1 d q2 q3 b b0 b1 r R c M a l : ℝ} {py : Fin 6 → ℝ}
    (hb : b = (1 - l) * b0 + l * b1) (hH : H ≤ (1 - l) * H0 + l * H1) (hM : 0 ≤ M)
    (z : Fin 8 → ℝ) :
    (1 - l) * test P H0 d q2 q3 py b0 r R c M a z + l * test P H1 d q2 q3 py b1 r R c M a z ≤
      test P H d q2 q3 py b r R c M a z := by
  unfold test
  rw [qf_split, qf_split, qf_split]
  have := mul_le_mul_of_nonneg_left hH (mul_nonneg hM (sq_nonneg (∑ j, z j)))
  subst hb
  nlinarith

theorem affine_nonneg {P H H0 H1 d q2 q3 b b0 b1 r R c M a l : ℝ} {py : Fin 6 → ℝ}
    (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hb : b = (1 - l) * b0 + l * b1) (hH : H ≤ (1 - l) * H0 + l * H1) (hM : 0 ≤ M)
    (z : Fin 8 → ℝ) (e0 : 0 ≤ test P H0 d q2 q3 py b0 r R c M a z)
    (e1 : 0 ≤ test P H1 d q2 q3 py b1 r R c M a z) :
    0 ≤ test P H d q2 q3 py b r R c M a z := by
  have := test_affine (P := P) (d := d) (q2 := q2) (q3 := q3) (py := py) (r := r) (R := R)
    (c := c) (a := a) hb hH hM z
  nlinarith [mul_nonneg (sub_nonneg.mpr hl1) e0, mul_nonneg hl e1]

section
variable {Ω K : Type} [Fintype Ω] [Fintype K] [DecidableEq K]

/-- The draft's first-charge entries `Lⱼ = E ℓ(1 + N − Zⱼ)`. -/
def Lfun (q : Law Ω) (S : Ω → Finset K) (r : ℝ) (j : K) : ℝ :=
  q.avg (fun w => Single.lengthCharge r (1 + (S w).card - zeta (S w) j))

/-- The draft's pair entries `D_jk = E d(2 + N − Zⱼ − Z_k)` off the diagonal, `0` on it. -/
def Dfun (q : Law Ω) (S : Ω → Finset K) (r R c M a : ℝ) (j k : K) : ℝ :=
  if j ≠ k then q.avg (fun w => Single.charge r R c M a (2 + (S w).card - zeta (S w) j -
    zeta (S w) k)) else 0

theorem block_eq_avg (q : Law Ω) (S : Ω → Finset K) (b r R c M a : ℝ) (h : K → ℝ) :
    Single.block b h (Lfun q S r) (Dfun q S r R c M a) =
      q.avg (fun w => ∑ j, ∑ k, h j * Rtr b r R c M a (S w) j k * h k) := by
  unfold Single.block
  rw [q.avg_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [q.avg_sum]
  refine sum_congr rfl fun k _ => ?_
  have e1 : (fun w => h j * Rtr b r R c M a (S w) j k * h k) = fun w =>
      (h j * h k * b) * (if j ≠ k then Single.charge r R c M a (2 + (S w).card - zeta (S w) j -
        zeta (S w) k) else 0) +
      ((h j * h k / 2) * Single.lengthCharge r (1 + (S w).card - zeta (S w) j) +
        (h j * h k / 2) * Single.lengthCharge r (1 + (S w).card - zeta (S w) k)) :=
    funext fun w => by unfold Rtr; ring
  rw [e1, q.avg_add, q.avg_add, q.avg_smul, q.avg_smul, q.avg_smul]
  have e2 : q.avg (fun w => if j ≠ k then Single.charge r R c M a (2 + (S w).card -
      zeta (S w) j - zeta (S w) k) else 0) = Dfun q S r R c M a j k := by
    unfold Dfun
    by_cases hjk : j ≠ k
    · simp only [if_pos hjk]
    · simp only [if_neg hjk]; exact q.avg_const 0
  rw [e2]
  unfold Lfun
  ring

end

/-- The per-child matrix input of `endpoint_hit` from the eight-coordinate test at finitely
many weight vectors. -/
theorem matrix_input {ι : Type} (s : Finset ι) (π : ι → ℝ) (hπ : ∀ σ ∈ s, 0 ≤ π σ)
    (hπ1 : ∑ σ ∈ s, π σ = 1) (Bv : ι → ℝ) (zs : ι → Fin 8 → ℝ)
    {P H d q2 q3 b r R c M a blk : ℝ} {py : Fin 6 → ℝ} (hPM : 0 ≤ P * M)
    (hblk : blk = ∑ σ ∈ s, π σ * Bv σ)
    (hB : ∀ σ ∈ s, Bv σ ≤ qf d q2 q3 py b r R c M a (zs σ))
    (hz : ∀ σ ∈ s, ∑ j, zs σ j = 1)
    (htest : ∀ σ ∈ s, 0 ≤ test P H d q2 q3 py b r R c M a (zs σ)) :
    0 ≤ P * (1 - d * (1 - q2) * (1 - q3) * py 0) - M * H - P * M * blk := by
  set A := P * (1 - d * (1 - q2) * (1 - q3) * py 0) - M * H
  have h1 : ∀ σ ∈ s, 0 ≤ π σ * (A - P * M * Bv σ) := by
    intro σ hσ
    have t := htest σ hσ
    unfold test at t
    rw [hz σ hσ, one_pow, mul_one] at t
    have := mul_le_mul_of_nonneg_left (hB σ hσ) hPM
    exact mul_nonneg (hπ σ hσ) (by linarith)
  have h2 := sum_nonneg h1
  have e : ∑ σ ∈ s, π σ * (A - P * M * Bv σ) = A - P * M * blk := by
    rw [hblk]
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, hπ1, one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun σ _ => by ring
  linarith

end Reservations.Exterior.ChildMatrix
