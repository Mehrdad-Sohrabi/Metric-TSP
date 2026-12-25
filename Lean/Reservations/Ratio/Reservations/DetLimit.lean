import Reservations.DetTree

/-!
# Determinantal laws are closed under limits (step c)

* `entry_bound`: a positive semidefinite contraction has entries in `[−1, 1]` (2×2 minors);
* `psd_of_limit`: positive semidefiniteness passes to limits of matrices;
* `detProb_closed`: if `f` is approximated pointwise to every `δ > 0` by determinantal weights,
  `f` is determinantal: the kernels lie in a compact box, a subsequence converges, and both sides of
  `∑_T g T ∏ z = det(1 + K(diag z − 1))` pass to the limit;
* `detProb_of_maxEntropy`: hence the probability vector of a max-entropy limit is determinantal
  with a positive semidefinite contraction kernel (`IsMaxEntropyLimit.of_closed` with step a).
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix Filter Topology
open scoped Classical

variable {E : Type} [Fintype E] [DecidableEq E]

theorem entry_bound {K : Matrix E E ℝ} (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef)
    (i j : E) : K i j ∈ Set.Icc (-1:ℝ) 1 := by
  have hd : ∀ l, 0 ≤ K l l ∧ K l l ≤ 1 := by
    intro l
    refine ⟨diag_nonneg hK l, ?_⟩
    have h := form_nonneg hK1 (Pi.single l 1)
    simp [mulVec_single_one, single_dotProduct, Matrix.sub_apply] at h
    linarith
  have hcs := form_cs hK (Pi.single i 1) (Pi.single j 1)
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply] at hcs
  have h1 : K i j ^ 2 ≤ 1 := hcs.trans (by nlinarith [hd i, hd j])
  have h2 : |K i j| ≤ 1 := by
    rw [← abs_one] at h1 ⊢
    exact sq_le_sq.mp (by simpa using h1)
  exact ⟨by linarith [neg_abs_le (K i j)], by linarith [le_abs_self (K i j)]⟩

theorem psd_of_limit {Ks : ℕ → Matrix E E ℝ} {K : Matrix E E ℝ}
    (hlim : Tendsto Ks atTop (𝓝 K)) (h : ∀ k, (Ks k).PosSemidef) : K.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · have hc : Tendsto (fun k => (Ks k)ᴴ) atTop (𝓝 Kᴴ) :=
      ((continuous_id.matrix_conjTranspose).tendsto K).comp hlim
    have he : (fun k => (Ks k)ᴴ) = Ks := funext fun k => (h k).1
    rw [he] at hc
    exact tendsto_nhds_unique hc hlim
  · have hc : Tendsto (fun k => star x ⬝ᵥ (Ks k *ᵥ x)) atTop (𝓝 (star x ⬝ᵥ (K *ᵥ x))) :=
      ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto
        K).comp hlim
    exact ge_of_tendsto hc (Eventually.of_forall fun k => (h k).dotProduct_mulVec_nonneg x)

/-- **Closedness of determinantal weights under pointwise approximation.** -/
theorem detProb_closed (f : Finset E → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ g, DetProb g ∧ ∀ T, |g T - f T| ≤ δ) : DetProb f := by
  choose g hg using fun k : ℕ => h (1 / ((k:ℝ) + 1)) (by positivity)
  choose Ks hKs using fun k => (hg k).1
  have hbox : IsCompact (Set.pi Set.univ fun _ : E => Set.pi Set.univ fun _ : E =>
      Set.Icc (-1:ℝ) 1 : Set (E → E → ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hin : ∀ k, (Ks k : E → E → ℝ) ∈ (Set.pi Set.univ fun _ : E => Set.pi Set.univ fun _ : E =>
      Set.Icc (-1:ℝ) 1 : Set (E → E → ℝ)) := fun k i _ j _ =>
    entry_bound (hKs k).1 (hKs k).2.1 i j
  obtain ⟨a, -, φ, hφ, hlim⟩ := hbox.tendsto_subseq hin
  set A : Matrix E E ℝ := Matrix.of a with hAdef
  have hlimM : Tendsto (fun k => Ks (φ k)) atTop (𝓝 A) := hlim
  have hK : A.PosSemidef := psd_of_limit hlimM fun k => (hKs (φ k)).1
  have hK1 : (1 - A).PosSemidef :=
    psd_of_limit (hlimM.const_sub 1) fun k => (hKs (φ k)).2.1
  refine ⟨A, hK, hK1, fun z => ?_⟩
  have hconv : ∀ T, Tendsto (fun k => g (φ k) T) atTop (𝓝 (f T)) := by
    intro T
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have h1 := (hg (φ k)).2 T
    have h2 : (N : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
    have h3 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hL : Tendsto (fun k => ∑ T, g (φ k) T * ∏ e ∈ T, z e) atTop
      (𝓝 (∑ T, f T * ∏ e ∈ T, z e)) :=
    tendsto_finsetSum _ fun T _ => (hconv T).mul_const _
  have hR : Tendsto (fun k => (1 + Ks (φ k) * (diagonal z - 1)).det) atTop
      (𝓝 ((1 + A * (diagonal z - 1)).det)) :=
    (((continuous_const.add (continuous_id.matrix_mul continuous_const)).matrix_det).tendsto
      _).comp hlimM
  have heq : (fun k => ∑ T, g (φ k) T * ∏ e ∈ T, z e) =
      fun k => (1 + Ks (φ k) * (diagonal z - 1)).det := funext fun k => (hKs (φ k)).2.2 z
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- **The max-entropy limit is determinantal** with a positive semidefinite contraction kernel. -/
theorem detProb_of_maxEntropy {n : ℕ} {x : Sym2 (Fin n) → ℝ} {μ : TSPGap.TreeDist n x}
    (h : TSPGap.IsMaxEntropyLimit μ) : DetProb μ.prob :=
  h.of_closed (P := DetProb) (fun f hf => detProb_closed f hf)
    (fun ν hν => detProb_of_lambdaUniform ν hν)

end Reservations.Exterior.Spectral
