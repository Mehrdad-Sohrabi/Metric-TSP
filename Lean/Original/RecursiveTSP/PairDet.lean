import TSPGap.TreeStability

/-!
# A diagonal determinant with two active labels

A direct rank-one update and one elimination give the mixed coefficient
formula even if several diagonal entries vanish. This avoids divisions by
eigenvalue complements at the boundary of the tree polytope.
-/

noncomputable section
namespace RecursiveTSP.Exterior
open Finset Matrix

section
variable {I : Type*} [DecidableEq I] [Fintype I]

private theorem diag_updated (d v : I → ℝ) (i : I) :
    ((diagonal d).updateRow i v).det = v i * ∏ j ∈ univ.erase i, d j := by
  rw [det_apply, sum_eq_single_of_mem 1 (mem_univ _)]
  · simp only [map_one,one_smul, Equiv.Perm.one_apply]
    rw [← mul_prod_erase _ _ (mem_univ i),updateRow_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [updateRow_ne (mem_erase.mp hj).1, diagonal_apply_eq]
  · intro σ _ hσ
    have hmov : ∃ j, σ j ≠ i ∧ σ j ≠ j := by
      by_contra! h
      apply hσ
      have hi : σ i = i := by
        by_contra hne
        exact hne (h i hne)
      ext j
      by_cases hj : σ j = i
      · exact (σ.injective (hj.trans hi.symm)).symm ▸ hi
      exact h j hj
    obtain ⟨j,hji,hj⟩ := hmov
    rw [prod_eq_zero (mem_univ j) (by rw [updateRow_ne hji, diagonal_apply_ne _ hj]),smul_zero]

private def activate (s : Finset I) (d u v : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => diagonal d i j + (if i ∈ s then u i else 0) * v j

private theorem det_activate (s : Finset I) (d u v : I → ℝ) :
    (activate s d u v).det = (∏ i, d i) + ∑ i ∈ s, u i*v i*∏ j ∈ univ.erase i, d j := by
  induction s using Finset.induction_on with
  | empty =>
    have he : activate ∅ d u v = diagonal d := by ext i j; simp [activate]
    rw [he,det_diagonal,sum_empty,add_zero]
  | @insert i s hi ih =>
    have hm : activate (insert i s) d u v =
        (activate s d u v).updateRow i (activate s d u v i + u i • v) := by
      ext a b
      by_cases ha : a = i
      · subst a; simp [activate,hi]
      · simp [activate,ha]
    have hd : ((activate s d u v).updateRow i v).det = ((diagonal d).updateRow i v).det := by
      apply det_eq_of_forall_row_eq_smul_add_const (fun j => if j ∈ s then u j else 0) i
        (by simp [hi])
      intro a b
      by_cases ha : a = i
      · subst a; simp [hi]
      · rw [updateRow_ne ha, updateRow_ne ha, updateRow_self]; rfl
    rw [hm,det_updateRow_add,updateRow_eq_self,det_updateRow_smul,hd,diag_updated,ih,sum_insert hi]
    ring

/-- Determinant of a singular or nonsingular diagonal matrix plus a
rank-one update. -/
theorem det_diag_rank_one (d u v : I → ℝ) :
    (diagonal d + vecMulVec u v).det = (∏ i, d i) + ∑ i, u i*v i*∏ j ∈ univ.erase i, d j := by
  have he : activate univ d u v = diagonal d + vecMulVec u v := by
    ext i j
    simp [activate,vecMulVec]
  rw [← he,det_activate]

end

section
variable {k : ℕ}

/-- The first coordinate corresponds to an eigenvalue of one. -/
def pairMatrix (d : Fin k → ℝ) (u v : Fin (k+1) → ℝ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  diagonal (Fin.cons 0 d) + vecMulVec u u + vecMulVec v v

/-- Evaluate the determinant by pivoting at the forced eigenvector. -/
theorem det_pairMatrix (d : Fin k → ℝ) (u v : Fin (k+1) → ℝ) :
    (pairMatrix d u v).det =
    (u 0 ^ 2 + v 0 ^ 2) * (∏ i, d i) +
      ∑ i : Fin k, (u 0 * v i.succ - v 0 * u i.succ)^2 * ∏ j ∈ univ.erase i, d j := by
  let a := u 0 ^ 2 + v 0 ^ 2
  let M := pairMatrix d u v
  let w := fun i : Fin k => u 0 * v i.succ - v 0 * u i.succ
  have h00 : M 0 0 = a := by simp [M,pairMatrix,a,vecMulVec,pow_two]
  by_cases ha : a = 0
  · have hu : u 0 = 0 := by unfold a at ha; nlinarith [sq_nonneg (v 0)]
    have hv : v 0 = 0 := by unfold a at ha; nlinarith [sq_nonneg (u 0)]
    have hz : M.det = 0 := by
      apply det_eq_zero_of_row_eq_zero 0
      intro j
      simp [M,pairMatrix,vecMulVec,hu,hv,diagonal_apply]
    change M.det = _
    simp [hz,hu,hv]
  let c := fun i => if i = 0 then 0 else -M i 0 / a
  let N := Matrix.of fun i j => M i j + c i * M 0 j
  have hdet : N.det = M.det :=
    det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have h0 : N 0 0 = a := by simp [N,c,h00]
  have hcol : ∀ i, i ≠ 0 → N i 0 = 0 := by
    intro i hi
    simp only [N,c,of_apply,ite_eq_right hi,h00]
    field_simp
    ring
  have hsmall : N.submatrix Fin.succ Fin.succ =
      diagonal d + vecMulVec (fun i => w i / a) w := by
    ext i j
    have ha₁ {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) : (X+Y) i j = X i j + Y i j := rfl
    simp only [submatrix_apply, N, of_apply, c, M,
      pairMatrix, ha₁, vecMulVec_apply, diagonal_apply, Fin.succ_inj, Fin.succ_ne_zero,
      (Fin.succ_ne_zero j).symm, ite_false, Fin.cons_succ, w]
    field_simp
    unfold a
    ring
  change M.det = _
  rw [← hdet,det_succ_column_zero, sum_eq_single_of_mem 0 (mem_univ _)
    (fun i _ hi => by rw [hcol i hi, mul_zero, zero_mul])]
  simp only [Fin.val_zero, pow_zero,one_mul,h0,Fin.succAbove_zero]
  rw [hsmall,det_diag_rank_one,mul_add,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change a * (w i / a * w i * _) = (w i)^2 * _
  field_simp

end
end RecursiveTSP.Exterior
