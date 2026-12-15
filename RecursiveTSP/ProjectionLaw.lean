import RecursiveTSP.BoundaryLaw
import TSPGap.TreeStability
import Mathlib.Topology.Maps.Proper.Basic

/-! Projection laws are closed under pointwise limits.
A compact cube contains every orthogonal projection, uniformly in the law.
We use unnormalised weights to allow limits on faces. -/
noncomputable section
namespace RecursiveTSP.Exterior
open TSPGap Matrix Finset Topology Filter
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def indMat (B : Finset I) : Matrix I I ℝ :=
  diagonal (fun e => if e ∈ B then 1 else 0)

def HasProjection (w : Finset I → ℝ) : Prop :=
  ∃ P : Matrix I I ℝ, Pᵀ = P ∧ P * P = P ∧
    ∀ B : Finset I, weightMass w (fun T => Disjoint T B) =
      totalMass w * (1 - P * indMat B).det

omit [DecidableEq I] in
private theorem bounded_projection {P : Matrix I I ℝ} (hs : Pᵀ = P) (hp : P * P = P) :
    ∀ i j, P i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have h (i j : I) : (P i j)^2 ≤ P i i := by
    have he := congrArg (fun M : Matrix I I ℝ => M i i)
      (show P * Pᵀ = P by rw [hs,hp])
    change (P * Pᵀ) i i = P i i at he
    simp only [Matrix.mul_apply, transpose_apply, ← sq] at he
    exact (single_le_sum (f := fun t => P i t ^ 2)
      (fun t _ => sq_nonneg _) (mem_univ j)).trans_eq he
  intro i j
  have hd : P i i ≤ 1 := by nlinarith [h i i,sq_nonneg (P i i - 1)]
  exact ⟨by nlinarith [h i j,sq_nonneg (P i j + 1)],by nlinarith [h i j,sq_nonneg (P i j - 1)]⟩

theorem closed_projection : IsClosed {w : Finset I → ℝ | HasProjection w} := by
  let Box := {P : Matrix I I ℝ | ∀ i j, P i j ∈ Set.Icc (-1 : ℝ) 1}
  have hBox : IsCompact Box := by
    exact isCompact_pi_infinite (fun i => isCompact_pi_infinite (fun _ => isCompact_Icc))
  let : CompactSpace ↥Box := isCompact_iff_compactSpace.mp hBox
  let X := (Finset I → ℝ) × ↥Box
  let M : X → Matrix I I ℝ := fun z => z.2.val
  have hc : Continuous M := continuous_subtype_val.comp continuous_snd
  let C := {z : X | (M z)ᵀ = M z ∧ M z * M z = M z ∧ ∀ B : Finset I,
    weightMass z.1 (fun T => Disjoint T B) = totalMass z.1 * (1 - M z * indMat B).det}
  have hcC : IsClosed C := by
    simp only [C,Set.ofPred_and]
    refine (isClosed_eq hc.matrix_transpose hc).inter
      ((isClosed_eq (hc.matrix_mul hc) hc).inter ?_)
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun B => isClosed_eq ?_ ?_
    · unfold weightMass
      refine continuous_finsetSum _ fun T _ => ?_
      by_cases h : Disjoint T B
      · simp only [ite_eq_left h]
        exact (continuous_apply _).comp continuous_fst
      simp only [ite_eq_right h]
      exact continuous_const
    · exact (continuous_finsetSum _ (fun T _ => (continuous_apply T).comp continuous_fst)).mul
        ((continuous_const.sub (hc.matrix_mul continuous_const)).matrix_det)
  have eq : {w : Finset I → ℝ | HasProjection w} = Prod.fst '' C := by
    ext w
    constructor
    · rintro ⟨P,hs,hp,hv⟩
      exact ⟨(w,⟨P,bounded_projection hs hp⟩),⟨hs,hp,hv⟩,rfl⟩
    · rintro ⟨⟨w,P⟩,⟨hs,hp,hv⟩,rfl⟩
      exact ⟨P.val,hs,hp,hv⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace C hcC

theorem projection_formula (A : Matrix J I ℝ) (hu : IsUnit (A*Aᵀ).det) :
    ∃ P : Matrix I I ℝ, Pᵀ = P ∧ P * P = P ∧
      ∀ B : Finset I, (A * (1 - indMat B) * Aᵀ).det =
        (A * Aᵀ).det * (1 - P * indMat B).det := by
  let G := A * Aᵀ
  have hi : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have ht : Gᵀ = G := by simp [G]
  refine ⟨Aᵀ * (G⁻¹ * A),?_,?_,?_⟩
  · rw [transpose_mul, transpose_mul, transpose_nonsing_inv,ht,transpose_transpose,
      Matrix.mul_assoc]
  · have hg : A * (Aᵀ * (G⁻¹ * A)) = A := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      change G * G⁻¹ * A = A
      rw [hi,Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc G⁻¹ A, hg]
  intro B
  rw [Matrix.mul_assoc Aᵀ, Matrix.det_one_sub_mul_comm, ← Matrix.det_mul]
  congr 1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  change G - A * indMat B * Aᵀ = G - G * G⁻¹ * A * indMat B * Aᵀ
  rw [hi,Matrix.one_mul]

end RecursiveTSP.Exterior
