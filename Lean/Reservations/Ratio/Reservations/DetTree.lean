import Reservations.SpectralCount
import TSPGap.TreeStability
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# λ-uniform spanning trees are determinantal (step a)

For positive weights `λ` on the edges of the complete graph on `k+1` vertices, with the reduced
incidence matrix `A`, `B = A diag(√λ)` and `G = B Bᵀ`:

* `eval_detPoly`, `eval_genPoly`, `tree_sum`: the matrix-tree theorem in real form,
  `∑_T [T spanning] ∏_{e∈T} z_e = det(A diag(z) Aᵀ)` (TSPGap's polynomial identity, evaluated);
* `lambda_kernel`: `G` is positive definite (full row rank), `K = Bᵀ G⁻¹ B` is a symmetric
  projection, and `∑_T [T spanning] ∏ λ_e z_e = Z · det(1 + K (diag z − 1))`,
  `Z = ∑_T [T spanning] ∏ λ_e` (Sylvester: `det(1 + XY) = det(1 + YX)`);
* `psd_of_proj`: a symmetric projection `K` has `K ⪰ 0` and `1 − K ⪰ 0`;
* `DetProb`, `detProb_of_lambdaUniform`: the probability vector of a λ-uniform `TreeDist` is
  determinantal with a positive semidefinite contraction kernel.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix TSPGap
open scoped Classical

/-- A weight on subsets of `E` is determinantal with a positive semidefinite contraction kernel. -/
def DetProb {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ) : Prop :=
  ∃ K : Matrix E E ℝ, K.PosSemidef ∧ (1 - K).PosSemidef ∧
    ∀ z : E → ℝ, ∑ T, f T * ∏ e ∈ T, z e = (1 + K * (diagonal z - 1)).det

section
variable {r m : Type} [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]

theorem eval_detPoly (A : Matrix r m ℝ) (z : m → ℝ) :
    MvPolynomial.eval z (detPoly A) = (A * diagonal z * Aᵀ).det := by
  rw [detPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, apply_ite]

end

theorem eval_genPoly {ι : Type} [Fintype ι] [DecidableEq ι] (w : Finset ι → ℝ) (z : ι → ℝ) :
    MvPolynomial.eval z (genPoly w) = ∑ S, w S * ∏ i ∈ S, z i := by
  simp [genPoly, map_sum, map_prod]

/-- **The matrix-tree theorem**, real form. -/
theorem tree_sum (k : ℕ) (z : Sym2 (Fin (k+1)) → ℝ) :
    ∑ T, (if IsSpanningTree (k+1) T then (1:ℝ) else 0) * ∏ e ∈ T, z e =
      (reducedIncidence k * diagonal z * (reducedIncidence k)ᵀ).det := by
  rw [← eval_genPoly, ← eval_detPoly]
  congr 1
  exact (detPoly_reducedIncidence_eq_treeGenPoly k).symm

/-- A symmetric projection and its complement are positive semidefinite. -/
theorem psd_of_proj {n : Type} [Fintype n] [DecidableEq n] {K : Matrix n n ℝ}
    (hs : Kᵀ = K) (hp : K * K = K) : K.PosSemidef ∧ (1 - K).PosSemidef := by
  have herm : ∀ M : Matrix n n ℝ, Mᵀ = M → M.IsHermitian := fun M hM => by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hM]
  have key : ∀ M : Matrix n n ℝ, Mᵀ = M → M * M = M → M.PosSemidef := by
    intro M hM hMM
    refine PosSemidef.of_dotProduct_mulVec_nonneg (herm M hM) fun x => ?_
    have e : star x ⬝ᵥ (M *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
      calc star x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((M * M) *ᵥ x) := by rw [star_trivial, hMM]
        _ = x ⬝ᵥ (M *ᵥ (M *ᵥ x)) := by rw [← mulVec_mulVec]
        _ = (x ᵥ* M) ⬝ᵥ (M *ᵥ x) := dotProduct_mulVec _ _ _
        _ = (Mᵀ *ᵥ x) ⬝ᵥ (M *ᵥ x) := by rw [mulVec_transpose]
        _ = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by rw [hM]
    rw [e]
    simpa using dotProduct_self_star_nonneg (M *ᵥ x)
  refine ⟨key K hs hp, key (1 - K) ?_ ?_⟩
  · rw [transpose_sub, transpose_one, hs]
  · rw [sub_mul, mul_sub, mul_sub, hp, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel

section
variable {r m : Type} [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]

theorem proj_symm (B : Matrix r m ℝ) : (Bᵀ * (B * Bᵀ)⁻¹ * B)ᵀ = Bᵀ * (B * Bᵀ)⁻¹ * B := by
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

theorem proj_idem (B : Matrix r m ℝ) (hu : IsUnit (B * Bᵀ).det) :
    (Bᵀ * (B * Bᵀ)⁻¹ * B) * (Bᵀ * (B * Bᵀ)⁻¹ * B) = Bᵀ * (B * Bᵀ)⁻¹ * B := by
  calc (Bᵀ * (B * Bᵀ)⁻¹ * B) * (Bᵀ * (B * Bᵀ)⁻¹ * B)
      = Bᵀ * ((B * Bᵀ)⁻¹ * (B * Bᵀ)) * (B * Bᵀ)⁻¹ * B := by simp only [Matrix.mul_assoc]
    _ = Bᵀ * (B * Bᵀ)⁻¹ * B := by rw [nonsing_inv_mul _ hu, Matrix.mul_one]

/-- `det(B diag(z) Bᵀ) = det(B Bᵀ) · det(1 + K (diag z − 1))`, `K = Bᵀ (B Bᵀ)⁻¹ B`. -/
theorem proj_det (B : Matrix r m ℝ) (hu : IsUnit (B * Bᵀ).det) (z : m → ℝ) :
    (B * diagonal z * Bᵀ).det =
      (B * Bᵀ).det * (1 + (Bᵀ * (B * Bᵀ)⁻¹ * B) * (diagonal z - 1)).det := by
  have h1 : B * diagonal z * Bᵀ =
      (B * Bᵀ) * (1 + ((B * Bᵀ)⁻¹ * B * (diagonal z - 1)) * Bᵀ) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    have h2 : (B * Bᵀ) * (((B * Bᵀ)⁻¹ * B * (diagonal z - 1)) * Bᵀ) =
        B * (diagonal z - 1) * Bᵀ := by
      simp only [← Matrix.mul_assoc]
      rw [mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rw [h1, det_mul, det_one_add_mul_comm]
  congr 2
  simp only [Matrix.mul_assoc]

end

/-- **λ-uniform spanning trees are determinantal**: with `K = Bᵀ (B Bᵀ)⁻¹ B`,
`B = A diag(√λ)`, the weighted tree sum is `Z · det(1 + K (diag z − 1))`. -/
theorem lambda_kernel (k : ℕ) (lam : Sym2 (Fin (k+1)) → ℝ) (hlam : ∀ e, 0 < lam e) :
    ∃ K : Matrix (Sym2 (Fin (k+1))) (Sym2 (Fin (k+1))) ℝ, Kᵀ = K ∧ K * K = K ∧
      ∀ z, ∑ T, (if IsSpanningTree (k+1) T then ∏ e ∈ T, lam e else 0) * ∏ e ∈ T, z e =
        (∑ T, (if IsSpanningTree (k+1) T then ∏ e ∈ T, lam e else 0)) *
          (1 + K * (diagonal z - 1)).det := by
  set A := reducedIncidence k with hA
  set s : Sym2 (Fin (k+1)) → ℝ := fun e => Real.sqrt (lam e) with hs
  set B := A * diagonal s with hB
  set G := B * Bᵀ with hG
  have hss : ∀ e, s e * s e = lam e := fun e => Real.mul_self_sqrt (hlam e).le
  have hspos : ∀ e, 0 < s e := fun e => Real.sqrt_pos.mpr (hlam e)
  have hBz : ∀ z, B * diagonal z * Bᵀ = A * diagonal (fun e => lam e * z e) * Aᵀ := by
    intro z
    rw [hB, transpose_mul, diagonal_transpose]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    funext e
    rw [← hss e]
    ring
  have hsum : ∀ z, ∑ T, (if IsSpanningTree (k+1) T then ∏ e ∈ T, lam e else 0) * ∏ e ∈ T, z e =
      (B * diagonal z * Bᵀ).det := by
    intro z
    rw [hBz, ← tree_sum]
    refine sum_congr rfl fun T _ => ?_
    split_ifs
    · rw [one_mul, prod_mul_distrib]
    · simp
  have hGdet : (∑ T, (if IsSpanningTree (k+1) T then ∏ e ∈ T, lam e else 0)) = G.det := by
    have h1 := hsum (fun _ => 1)
    simp only [prod_const_one, mul_one, diagonal_one, Matrix.mul_one] at h1
    exact h1
  -- `G` is positive definite: `A` has full row rank and `√λ > 0`
  have hGt : Gᵀ = G := by rw [hG, transpose_mul, transpose_transpose]
  have hpd : G.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hGt]
    · rw [star_trivial, hG, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      have hne : Bᵀ *ᵥ x ≠ 0 := by
        intro h0
        apply hx
        apply fullRowRank_reducedIncidence k x
        funext e
        have he := congrFun h0 e
        rw [mulVec_transpose, hB, ← vecMul_vecMul, vecMul_diagonal] at he
        simp only [Pi.zero_apply] at he
        rcases mul_eq_zero.mp he with h | h
        · exact h
        · exact absurd h (hspos e).ne'
      have hpos : 0 ≤ (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by
        simpa using dotProduct_self_star_nonneg (Bᵀ *ᵥ x)
      rcases hpos.lt_or_eq with h | h
      · simpa using h
      · exfalso
        apply hne
        exact dotProduct_self_eq_zero.mp (by simpa using h.symm)
  have hu : IsUnit G.det := (ne_of_gt hpd.det_pos).isUnit
  refine ⟨Bᵀ * G⁻¹ * B, proj_symm B, proj_idem B hu, fun z => ?_⟩
  rw [hsum, hGdet, hG]
  exact proj_det B hu z

/-- **The probability vector of a λ-uniform tree distribution is determinantal.** -/
theorem detProb_of_lambdaUniform {n : ℕ} {y : Sym2 (Fin n) → ℝ} (ν : TreeDist n y)
    (hν : IsLambdaUniform ν) : DetProb ν.prob := by
  obtain ⟨lam, hlam, Z, hZ, hprob⟩ := hν
  obtain ⟨T₀, hT₀⟩ : ∃ T, ν.prob T ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : (1 : ℝ) = 0 := by
      rw [← ν.total]
      exact Finset.sum_eq_zero fun T _ => hc T
    norm_num at h1
  have hnonempty : Nonempty (Fin n) := (ν.support_spanningTree T₀ hT₀).2.2.nonempty
  have hn0 : n ≠ 0 := by
    intro h
    subst h
    exact (Classical.choice hnonempty).elim0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hfull : ∀ T, ν.prob T = Z⁻¹ * (if IsSpanningTree (k+1) T then ∏ e ∈ T, lam e else 0) := by
    intro T
    by_cases hst : IsSpanningTree (k+1) T
    · rw [if_pos hst, hprob T hst, div_eq_inv_mul]
    · rw [if_neg hst, mul_zero]
      by_contra hc
      exact hst (ν.support_spanningTree T hc)
  obtain ⟨K, hs, hp, hK⟩ := lambda_kernel k lam hlam
  obtain ⟨h1, h2⟩ := psd_of_proj hs hp
  have hW : (∑ T, (if IsSpanningTree (k+1) T then ∏ e ∈ T, lam e else 0)) = Z := by
    have := ν.total
    simp_rw [hfull, ← mul_sum] at this
    field_simp at this
    linarith
  refine ⟨K, h1, h2, fun z => ?_⟩
  simp_rw [hfull, mul_assoc, ← mul_sum]
  rw [hK z, hW, ← mul_assoc, inv_mul_cancel₀ hZ.ne', one_mul]

end Reservations.Exterior.Spectral
