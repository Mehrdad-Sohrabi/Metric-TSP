import RecursiveTSP.RegionScore
import TSPGap.TreeDistBridge
import TSPGap.Fact28Functional
import TSPGap.BernoulliRecursion
import TSPGap.TreeFace
import TSPGap.ThreeAtomFace
import TSPGap.RayleighCondition

/-!
# The conditional tree law for a tested region

The event on which the sampled tree spans a fixed region is a maximum
face of its edge distribution. We prove stability, conditional independence,
and the quantitative changes in the exterior and interior means using
TSPGap's fixed-rank and max-entropy lemmas.
-/
noncomputable section
namespace RecursiveTSP.RegionScore
open Finset TSPGap

section Law
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : Finset ι → ℝ} {r : ℕ}

/-- Convert the Bernoulli rank law into the two data used for a proposal. -/
theorem spectrum_of_stable (hs : IsRealStable (genPoly w))
    (hw : FixedRankNormalized r w) (F : Finset ι) :
    ∃ (m : ℕ) (p : Fin m → ℝ), (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
      (∑ i, p i) = expCard w F ∧
      Exterior.sole univ p p = avg w (fun T => hit (T ∩ F).card) := by
  classical
  have hr : FixedRankWeight r w := fun T hT => by
    by_contra h
    exact hT (hw.supported T h)
  obtain ⟨m,p,hp,hl⟩ := exists_bernoulli_rank_law hs hr hw.nonneg hw.total F
  refine ⟨m,p,fun i => ⟨(hp i).1.le,(hp i).2⟩, (expCard_eq_sum_of_rankLaw hl).symm, ?_⟩
  have heq : Exterior.sole univ p p = Bernoulli.probCount p 1 :=
    (probCount_one_eq p).symm
  rw [heq, ← hl]
  unfold weightMass avg hit
  exact sum_congr rfl fun T _ => by by_cases h : (T ∩ F).card = 1 <;> simp [h]

/-- Pairwise negative edge correlation suffices for negative covariance
of any two disjoint label counts. -/
theorem disjoint_counts (hs : IsRealStable (genPoly w)) (ht : (∑ T, w T) = 1)
    {D E : Finset ι} (hd : Disjoint D E) :
    avg w (fun T => ((T ∩ D).card : ℝ) * (T ∩ E).card) ≤
      expCard w D * expCard w E := by
  classical
  let a (i : ι) (T : Finset ι) := if i ∈ T then (1:ℝ) else 0
  have hc (T F : Finset ι) : ((T ∩ F).card : ℝ) = ∑ i ∈ F, a i T := by
    unfold a
    rw [sum_boole, filter_mem_eq_inter, inter_comm]
  have heq : avg w (fun T => ((T ∩ D).card : ℝ) * (T ∩ E).card) =
      ∑ i ∈ D, ∑ j ∈ E, ∑ T : Finset ι, w T * (a i T * a j T) := by
    unfold avg
    simp_rw [hc, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [heq, expCard_eq_sum_marginal, expCard_eq_sum_marginal, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hne : i ≠ j := fun he => disjoint_left.mp hd (he ▸ hi) hj
  have h := negCorrelation_of_rayleighNonneg (rayleighNonneg_genPoly hs) hne
  rw [ht, one_mul, sum_filter, sum_filter, sum_filter] at h
  have hw' (k : ι) : weightMass w (fun T => k ∈ T) =
      ∑ T, if k ∈ T then w T else 0 := by
    unfold weightMass
    exact sum_congr rfl fun T _ => by by_cases hh : k ∈ T <;> simp [hh]
  rw [hw',hw']
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun T _ => by
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [a,hi,hj]

theorem nested_counts (hs : IsRealStable (genPoly w)) (ht : (∑ T, w T) = 1)
    {D E : Finset ι} (hd : D ⊆ E) :
    avg w (fun T => ((T ∩ D).card : ℝ) * (((T ∩ E).card : ℝ) - (T ∩ D).card)) ≤
      avg w (fun T => ((T ∩ D).card : ℝ)) *
        avg w (fun T => ((T ∩ E).card : ℝ) - (T ∩ D).card) := by
  have h (T : Finset ι) : ((T ∩ E).card : ℝ) - (T ∩ D).card =
      ((T ∩ (E \ D)).card : ℝ) := by
    have he : T ∩ (E \ D) = (T ∩ E) \ (T ∩ D) := by
      ext i
      simp only [mem_inter,mem_sdiff]
      tauto
    have hi : T ∩ D ⊆ T ∩ E := inter_subset_inter Subset.rfl hd
    rw [he,card_sdiff_of_subset hi,Nat.cast_sub (card_le_card hi)]
  simp_rw [h]
  exact disjoint_counts hs ht (show Disjoint D (E \ D) from disjoint_sdiff_self_right)
end Law

abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {μ : TreeDist n x} {P : Finset (Fin n)}

/-- Local hypotheses for a root-free tested region on the split instance. -/
structure Tested (μ : TreeDist n x) (P : Finset (Fin n)) : Prop where
  entropy : IsMaxEntropyLimit μ
  nonempty : P.Nonempty
  degree : ∀ u ∈ P, cutSum x {u} = 2
  lower : 2 ≤ cutSum x P
  upper : cutSum x P < 4

def excess (x : Sym2 (Fin n) → ℝ) (P : Finset (Fin n)) := cutSum x P - 2

def mass (μ : TreeDist n x) (P : Finset (Fin n)) :=
  totalMass (faceWeight μ.prob (indicatorCost (internalEdges P)) (P.card-1))

def cond (μ : TreeDist n x) (P : Finset (Fin n)) :=
  faceDist μ.prob (indicatorCost (internalEdges P)) (P.card-1)

namespace Tested
variable (h : Tested μ P)
include h

theorem nonneg : 0 ≤ excess x P := sub_nonneg.mpr h.lower
theorem small : excess x P < 2 := by unfold excess; linarith [h.upper]

theorem supported (T : Edges n) (hT : μ.prob T ≠ 0) :
    (T ∩ internalEdges P).card ≤ P.card - 1 := by
  rw [inter_comm]
  have hp := card_internal_inter_add_one_le (μ.support_spanningTree T hT) h.nonempty
  omega

theorem deficiency : faceDeficiency μ.prob (internalEdges P) (P.card-1) = excess x P / 2 := by
  have hp : 1 ≤ P.card := card_pos.mpr h.nonempty
  rw [faceDeficiency, expCard_prob_internalEdges, sum_internalEdges_eq_of_degree h.degree,
    Nat.cast_sub hp, Nat.cast_one, excess]
  ring

theorem probability : 1 - excess x P / 2 ≤ mass μ P := by
  rw [← h.deficiency]
  exact one_sub_faceDeficiency_le_faceMass μ.weightNonneg μ.total h.supported

theorem mass_pos : 0 < mass μ P := by linarith [h.probability,h.small]

theorem stable : IsRealStable (genPoly (cond μ P)) :=
  isRealStable_genPoly_maxFaceDist h.entropy.treeRealStable μ.fixedRankWeight
    μ.weightNonneg h.supported h.mass_pos

theorem normalized : FixedRankNormalized (n-1) (cond μ P) :=
  fixedRankNormalized_faceDist μ.fixedRankWeight μ.weightNonneg h.mass_pos

theorem inside_mean {D : Edges n} (hd : D ⊆ internalEdges P) :
    expCard (cond μ P) D ≤ expCard μ.prob D + excess x P / 2 := by
  rw [cond, expCard_faceDist, ← mass, div_le_iff₀ h.mass_pos, ← h.deficiency]
  exact expCard_face_inside_upper h.entropy.treeRealStable μ.fixedRankWeight
    μ.weightNonneg μ.total h.supported hd

theorem outside_mean {D : Edges n} (hd : D ⊆ (internalEdges P)ᶜ) :
    expCard μ.prob D - excess x P / 2 ≤ expCard (cond μ P) D ∧
    expCard (cond μ P) D ≤ expCard μ.prob D := by
  rw [cond, expCard_faceDist, ← mass, le_div_iff₀ h.mass_pos, div_le_iff₀ h.mass_pos, ← h.deficiency]
  exact ⟨expCard_face_outside_lower h.entropy.treeRealStable μ.fixedRankWeight
    μ.weightNonneg μ.total h.supported hd,
    expCard_face_outside_upper h.entropy.treeRealStable μ.fixedRankWeight
    μ.weightNonneg μ.total h.supported hd⟩

theorem integral (f : Edges n → ℝ) :
    eventInt μ.prob (InducesTreeOn P) f = avg (cond μ P) f * mass μ P := by
  classical
  rw [eventInt, avg, sum_mul]
  refine sum_congr rfl fun T _ => ?_
  have hm : cond μ P T * mass μ P =
      if (T ∩ internalEdges P).card = P.card-1 then μ.prob T else 0 := by
    rw [cond,faceDist,← mass,div_mul_cancel₀ _ h.mass_pos.ne', faceWeight_indicatorCost_apply]
  rw [mul_right_comm (cond μ P T), hm]
  by_cases ht : μ.prob T = 0
  · simp [ht]
  have he : InducesTreeOn P T ↔ (T ∩ internalEdges P).card = P.card-1 := by
    rw [inducesTreeOn_iff_card (μ.support_spanningTree _ ht),inter_comm]
    have hp := card_pos.mpr h.nonempty
    omega
  by_cases hc : InducesTreeOn P T
  · rw [ite_eq_left hc, ite_eq_left (he.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (he.not.mp hc), zero_mul]

theorem mass_eq : mass μ P = eventInt μ.prob (InducesTreeOn P) (fun _ => 1) := by
  rw [h.integral]
  have ht : avg (cond μ P) (fun _ => 1) = 1 := by
    unfold avg
    simp only [mul_one]
    exact h.normalized.total
  rw [ht,one_mul]

theorem independent {f g : Edges n → ℝ}
    (hf : InsideFunctionDetermined P f) (hg : OutsideFunctionDetermined P g) :
    avg (cond μ P) (fun T => f T * g T) = avg (cond μ P) f * avg (cond μ P) g := by
  have he := h.entropy.treeCondIndep.functional P hf hg
  rw [← h.mass_eq,h.integral,h.integral,h.integral] at he
  apply mul_right_cancel₀ (pow_ne_zero 2 h.mass_pos.ne')
  linarith only [he]

end Tested
end RecursiveTSP.RegionScore
