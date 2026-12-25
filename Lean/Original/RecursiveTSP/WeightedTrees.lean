import RecursiveTSP.ProjectionLaw

/-!
# Projection law for weighted trees and their limits
The Cauchy–Binet expansion for the reduced incidence matrix counts exactly
the trees avoiding B. Dividing by the unrestricted determinant gives the
orthogonal projection formula. The limit step is applied after tilting.
-/
noncomputable section
namespace RecursiveTSP.Exterior
open TSPGap Finset Matrix Classical Topology Filter
variable {n k : ℕ}

def treeWeight (l : Sym2 (Fin n) → ℝ) (T : Labels n) : ℝ :=
  if IsSpanningTree n T then ∏ e ∈ T, l e else 0

def weightedMatrix (l : Sym2 (Fin (k+1)) → ℝ) :=
  reducedIncidence k * diagonal (fun e => Real.sqrt (l e))

theorem avoiding_det {l : Sym2 (Fin (k+1)) → ℝ} (hl : ∀ e, 0 < l e)
    (B : Labels (k+1)) :
    (weightedMatrix l * (1 - indMat B) * (weightedMatrix l)ᵀ).det =
      weightMass (treeWeight l) (fun T => Disjoint T B) := by
  let d := fun e => if e ∈ B then 0 else l e
  have hd : diagonal (fun e => Real.sqrt (l e)) * (1 - indMat B) *
      diagonal (fun e => Real.sqrt (l e)) = diagonal d := by
    have he : (1 : Matrix (Sym2 (Fin (k+1))) _ ℝ) - indMat B =
        diagonal (fun e => 1 - (if e ∈ B then (1:ℝ) else 0)) := by
      rw [← diagonal_sub,diagonal_one]; rfl
    rw [he,diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext e
    by_cases h : e ∈ B <;> simp [d,h,Real.mul_self_sqrt (hl e).le]
  rw [weightedMatrix,transpose_mul,diagonal_transpose,
    Matrix.mul_assoc (reducedIncidence k), ← Matrix.mul_assoc _ (diagonal _),
    Matrix.mul_assoc (reducedIncidence k),hd,det_weighted_eq_sum_gramMinor, Fintype.card_fin]
  let g := fun T => if Disjoint T B then treeWeight l T else 0
  have hsum : weightMass (treeWeight l) (fun T => Disjoint T B) =
      ∑ T ∈ powersetCard k (univ : Labels (k+1)), g T := by
    symm
    refine Eq.trans (b := ∑ T, g T) ?_ ?_
    swap
    ·
      refine sum_congr rfl fun T _ => ?_
      by_cases h : Disjoint T B <;> simp [g,h]
    refine sum_subset (subset_univ _) ?_
    intro T _ hT
    have hn : ¬ IsSpanningTree (k+1) T :=
      fun h => hT (mem_powersetCard_univ.mpr (by simpa using h.2.1))
    simp [g,treeWeight,hn]
  rw [hsum]
  refine sum_congr rfl fun T hT => ?_
  rw [gramMinor_reducedIncidence k (mem_powersetCard_univ.mp hT)]
  by_cases h : Disjoint T B
  · have he : (∏ e ∈ T, d e) = ∏ e ∈ T, l e :=
      prod_congr rfl fun i hi => ite_eq_right (fun hm => disjoint_left.mp h hi hm)
    rw [he]
    simp [g,h,treeWeight,ite_mul]
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h
  rw [prod_eq_zero hi (show d i = 0 by simp [d,hi']),mul_zero]
  simp [g,h]

theorem weighted_projection {l : Sym2 (Fin (k+1)) → ℝ} (hl : ∀ e, 0 < l e)
    (ht : ∃ T, IsSpanningTree (k+1) T) : HasProjection (treeWeight l) := by
  have he : (weightedMatrix l * (weightedMatrix l)ᵀ).det = totalMass (treeWeight l) := by
    simpa [indMat,weightMass,totalMass] using avoiding_det hl ∅
  have hp : 0 < totalMass (treeWeight l) := by
    obtain ⟨T,hT⟩ := ht
    refine sum_pos' (fun S _ => ?_) ⟨T, mem_univ _, ?_⟩
    · exact ite_nonneg (prod_nonneg fun e _ => (hl e).le) le_rfl
    · simpa [treeWeight,hT] using prod_pos (s := T) (fun e _ => hl e)
  obtain ⟨P,hs,hi,hv⟩ := projection_formula (weightedMatrix l)
    (isUnit_iff_ne_zero.mpr (he.trans_ne hp.ne'))
  refine ⟨P,hs,hi,fun B => ?_⟩
  rw [← avoiding_det hl, hv, he]

theorem HasProjection.scale {I : Type*} [Fintype I] [DecidableEq I] {w : Finset I → ℝ}
    (h : HasProjection w) (a : ℝ) : HasProjection (fun T => a * w T) := by
  obtain ⟨P,hs,hi,hv⟩ := h
  refine ⟨P,hs,hi,fun B => ?_⟩
  have h' := congrArg (fun v => a * v) (hv B)
  change a * weightMass w (fun T => Disjoint T B) = a * (totalMass w * (1 - P * indMat B).det) at h'
  rw [← mul_assoc] at h'
  simpa only [weightMass, totalMass, mul_sum, mul_ite, mul_zero] using h'

theorem tilted_lambda {y : Sym2 (Fin n) → ℝ} (ν : TreeDist n y) (hν : IsLambdaUniform ν)
    (f : Sym2 (Fin n) → ℝ) (hf : ∀ e, 0 < f e) (z : ℝ) :
    HasProjection (fun T => z * (ν.prob T * ∏ e ∈ T, f e)) := by
  obtain ⟨l,hl,Z,_,hprob⟩ := hν
  obtain ⟨T,hT⟩ : ∃ T, ν.prob T ≠ 0 := by
    by_contra! hn
    have he := ν.total
    simp [hn] at he
  have htree := ν.support_spanningTree T hT
  have hn : n ≠ 0 := by
    obtain ⟨i⟩ := htree.2.2.nonempty
    exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have he : (fun T => z * (ν.prob T * ∏ e ∈ T, f e)) =
      (fun T => (z/Z) * treeWeight (fun e => l e * f e) T) := by
    funext S
    by_cases h : IsSpanningTree (k+1) S
    · rw [hprob S h,treeWeight,ite_eq_left h,prod_mul_distrib]; ring
    have hz : ν.prob S = 0 := by_contra fun hh => h (ν.support_spanningTree S hh)
    simp [treeWeight,h,hz]
  rw [he]
  exact (weighted_projection (l := fun e => l e * f e) (fun e => mul_pos (hl e) (hf e))
    ⟨T,htree⟩).scale _

theorem tilted_projection {y : Sym2 (Fin n) → ℝ} (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (f : Sym2 (Fin n) → ℝ) (hf : ∀ e, 0 < f e) (z : ℝ) :
    HasProjection (fun T => z * (μ.prob T * ∏ e ∈ T, f e)) := by
  let W := fun (g : Labels n → ℝ) T => z * (g T * ∏ e ∈ T, f e)
  have hc : Continuous W := continuous_pi fun T =>
    continuous_const.mul ((continuous_apply T).mul continuous_const)
  have hp : LimitClosed (fun g => HasProjection (W g)) := by
    intro g hg
    choose v hv ha using fun k : ℕ => hg (1 / (k+1)) (by positivity)
    exact closed_projection.mem_of_tendsto
      ((hc.tendsto g).comp (tendsto_of_approx ha)) (Eventually.of_forall hv)
  exact hμ.holds hp (fun ν hν => tilted_lambda ν hν f hf z)

end RecursiveTSP.Exterior
