import Reservations.DetLimit
import Reservations.TreeEvents

/-!
# Conditioning on a tree inside `P` keeps the law determinantal (step b)

The event `InducesTreeOn P` is the top layer of the internal edge count. Scaling the internal
weights by `t⁻¹` and letting `t → 0⁺` concentrates any λ-uniform law on that layer:

* `detProb_weights`: normalized positive weights on spanning trees are determinantal;
* `scaled_weight`: with internal weights `λ_e/t`, the tree weight is `t^{-m(T)} ∏ λ` where
  `m(T) = |E(P) ∩ T| ≤ |P| − 1`, with equality exactly on `InducesTreeOn P`;
* `detProb_cond_weights`: the λ-uniform law conditioned on `InducesTreeOn P` is a limit of
  normalized scaled weights, hence determinantal (`detProb_closed`);
* `detProb_cond_maxEntropy`: for a max-entropy limit `μ` with `μ(InducesTreeOn P) > 0`, the
  conditioned probability vector is determinantal with a positive semidefinite contraction kernel
  (the conditioned approximants converge, and `detProb_closed` again).
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix Filter Topology TSPGap
open scoped Classical

/-- Normalized positive weights on spanning trees are determinantal. -/
theorem detProb_weights (k : ℕ) (lam : Sym2 (Fin (k+1)) → ℝ) (hlam : ∀ e, 0 < lam e)
    (hW0 : 0 < ∑ T, (if IsSpanningTree (k+1) T then ∏ e ∈ T, lam e else 0)) :
    DetProb (fun T => (if IsSpanningTree (k+1) T then ∏ e ∈ T, lam e else 0) /
      ∑ T, (if IsSpanningTree (k+1) T then ∏ e ∈ T, lam e else 0)) := by
  obtain ⟨K, hs, hp, hK⟩ := lambda_kernel k lam hlam
  obtain ⟨h1, h2⟩ := psd_of_proj hs hp
  refine ⟨K, h1, h2, fun z => ?_⟩
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  rw [hK z]
  field_simp

section
variable {n : ℕ}

/-- The weight of the polynomial `t ↦ [T spanning] t^{r − m(T)} ∏ λ`, `r = |P| − 1`. -/
def layerWeight (P : Finset (Fin n)) (lam : Sym2 (Fin n) → ℝ) (t : ℝ) (T : Finset (Sym2 (Fin n))) :
    ℝ :=
  if IsSpanningTree n T then t ^ (P.card - 1 - (internalEdges P ∩ T).card) * ∏ e ∈ T, lam e
  else 0

theorem layerWeight_zero {P : Finset (Fin n)} (hP : P.Nonempty) (lam : Sym2 (Fin n) → ℝ)
    (T : Finset (Sym2 (Fin n))) :
    layerWeight P lam 0 T = if InducesTreeOn P T then ∏ e ∈ T, lam e else 0 := by
  unfold layerWeight
  by_cases hT : IsSpanningTree n T
  · have hle := card_internal_inter_add_one_le hT hP
    have hiff := Reservations.Exterior.Trees.tree_event_card hP hT
    rw [if_pos hT]
    by_cases hA : InducesTreeOn P T
    · rw [if_pos hA, hiff.mp hA, Nat.sub_self, pow_zero, one_mul]
    · rw [if_neg hA, zero_pow, zero_mul]
      intro h0
      apply hA
      apply hiff.mpr
      omega
  · rw [if_neg hT, if_neg fun h => hT h.1]

theorem continuous_layerWeight (P : Finset (Fin n)) (lam : Sym2 (Fin n) → ℝ)
    (T : Finset (Sym2 (Fin n))) : Continuous fun t => layerWeight P lam t T := by
  unfold layerWeight
  split
  · exact (continuous_pow _).mul continuous_const
  · exact continuous_const

/-- With internal weights `λ_e / t`, the tree weight is `t^{-r}` times the layer weight. -/
theorem scaled_weight {P : Finset (Fin n)} (hP : P.Nonempty) (lam : Sym2 (Fin n) → ℝ) {t : ℝ}
    (ht : 0 < t) (T : Finset (Sym2 (Fin n))) :
    (if IsSpanningTree n T then ∏ e ∈ T, (if e ∈ internalEdges P then t⁻¹ else 1) * lam e
      else 0) = (t⁻¹) ^ (P.card - 1) * layerWeight P lam t T := by
  unfold layerWeight
  by_cases hT : IsSpanningTree n T
  · rw [if_pos hT, if_pos hT, prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one,
      filter_mem_eq_inter, inter_comm]
    have hle := card_internal_inter_add_one_le hT hP
    set m := (internalEdges P ∩ T).card
    have hr : P.card - 1 = (P.card - 1 - m) + m := by omega
    rw [hr, pow_add, Nat.add_sub_cancel]
    have : (t⁻¹) ^ (P.card - 1 - m) * t ^ (P.card - 1 - m) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]
    calc (t⁻¹) ^ m * ∏ e ∈ T, lam e
        = ((t⁻¹) ^ (P.card - 1 - m) * t ^ (P.card - 1 - m)) * ((t⁻¹) ^ m * ∏ e ∈ T, lam e) := by
          rw [this, one_mul]
      _ = (t⁻¹) ^ (P.card - 1 - m) * (t⁻¹) ^ m * (t ^ (P.card - 1 - m) * ∏ e ∈ T, lam e) := by
          ring
  · rw [if_neg hT, if_neg hT, mul_zero]

end

/-- **The λ-uniform law conditioned on `InducesTreeOn P` is determinantal.** -/
theorem detProb_cond_weights (k : ℕ) (P : Finset (Fin (k+1))) (hP : P.Nonempty)
    (lam : Sym2 (Fin (k+1)) → ℝ) (hlam : ∀ e, 0 < lam e)
    (hWA : 0 < ∑ T, (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0)) :
    DetProb (fun T => (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0) /
      ∑ T, (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0)) := by
  set c : Finset (Sym2 (Fin (k+1))) → ℝ := fun T =>
    (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0) /
      ∑ T, (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0) with hc
  -- the normalized layer weights at `t`
  set F : ℝ → Finset (Sym2 (Fin (k+1))) → ℝ := fun t T =>
    layerWeight P lam t T / ∑ T', layerWeight P lam t T' with hF
  have hF0 : ∀ T, F 0 T = c T := by
    intro T
    simp only [hF, hc, layerWeight_zero hP]
  have hcont : ∀ T, ContinuousAt (fun t => F t T) 0 := by
    intro T
    refine ((continuous_layerWeight P lam T).continuousAt).div
      (continuous_finsetSum _ fun T' _ => continuous_layerWeight P lam T').continuousAt ?_
    simp only [layerWeight_zero hP]
    exact hWA.ne'
  -- positivity of the layer weights at positive `t`
  have hpos : ∀ t, 0 < t → 0 < ∑ T', layerWeight P lam t T' := by
    intro t ht
    obtain ⟨T₀, hT₀⟩ : ∃ T, 0 < (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0) := by
      by_contra hcon
      push Not at hcon
      exact absurd (sum_nonpos fun T _ => hcon T) (not_le.mpr hWA)
    have hA : InducesTreeOn P T₀ := by
      by_contra hn
      rw [if_neg hn] at hT₀
      exact lt_irrefl _ hT₀
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun T => layerWeight P lam t T)
      (fun T _ => ?_) (mem_univ T₀))
    · unfold layerWeight
      rw [if_pos hA.1]
      exact mul_pos (pow_pos ht _) (prod_pos fun e _ => hlam e)
    · unfold layerWeight
      split
      · exact mul_nonneg (pow_nonneg ht.le _) (prod_nonneg fun e _ => (hlam e).le)
      · exact le_rfl
  -- at positive `t`, `F t` is the normalized law of the scaled weights
  have hdet : ∀ t, 0 < t → DetProb (F t) := by
    intro t ht
    have hlam' : ∀ e, 0 < (if e ∈ internalEdges P then t⁻¹ else 1) * lam e := by
      intro e
      split
      · exact mul_pos (inv_pos.mpr ht) (hlam e)
      · rw [one_mul]; exact hlam e
    have hsum : ∑ T, (if IsSpanningTree (k+1) T then
        ∏ e ∈ T, (if e ∈ internalEdges P then t⁻¹ else 1) * lam e else 0) =
        (t⁻¹) ^ (P.card - 1) * ∑ T', layerWeight P lam t T' := by
      rw [mul_sum]
      exact sum_congr rfl fun T _ => scaled_weight hP lam ht T
    have hW0 : 0 < ∑ T, (if IsSpanningTree (k+1) T then
        ∏ e ∈ T, (if e ∈ internalEdges P then t⁻¹ else 1) * lam e else 0) := by
      rw [hsum]
      exact mul_pos (pow_pos (inv_pos.mpr ht) _) (hpos t ht)
    have h := detProb_weights k _ hlam' hW0
    have hfun : (fun T => (if IsSpanningTree (k+1) T then
        ∏ e ∈ T, (if e ∈ internalEdges P then t⁻¹ else 1) * lam e else 0) /
        ∑ T, (if IsSpanningTree (k+1) T then
          ∏ e ∈ T, (if e ∈ internalEdges P then t⁻¹ else 1) * lam e else 0)) = F t := by
      funext T
      rw [hsum, scaled_weight hP lam ht T, hF]
      have h1 : (t⁻¹) ^ (P.card - 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero ht.ne')
      field_simp
    rwa [hfun] at h
  -- `c` is approximated by `F t` as `t → 0⁺`
  refine detProb_closed c fun δ hδ => ?_
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ T, |F t T - c T| < δ := by
    rw [eventually_all]
    intro T
    have h := (hcont T).tendsto
    rw [hF0 T] at h
    have h' : Tendsto (fun t => F t T) (𝓝[>] 0) (𝓝 (c T)) := h.mono_left nhdsWithin_le_nhds
    have := (Metric.tendsto_nhds.mp h') δ hδ
    exact this.mono fun t ht => by rwa [Real.dist_eq] at ht
  have hev2 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htpos⟩ := (hev.and hev2).exists
  exact ⟨F t, hdet t htpos, fun T => (ht T).le⟩

/-- **The conditioned max-entropy limit is determinantal**: for `μ(InducesTreeOn P) > 0`,
`T ↦ 1{InducesTreeOn P T} μ(T)/μ(InducesTreeOn P)` has a positive semidefinite contraction
kernel. -/
theorem detProb_cond_maxEntropy {n : ℕ} {x : Sym2 (Fin n) → ℝ} {μ : TreeDist n x}
    (hμ : IsMaxEntropyLimit μ) (P : Finset (Fin n)) (hP : P.Nonempty)
    (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    DetProb (fun T => if InducesTreeOn P T then μ.prob T / μ.probEvent (InducesTreeOn P)
      else 0) := by
  -- `n = k + 1`
  obtain ⟨v, _⟩ := hP
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := v.pos; omega⟩
  have hP' : P.Nonempty := ⟨v, by assumption⟩
  set cμ : Finset (Sym2 (Fin (k+1))) → ℝ := fun T =>
    if InducesTreeOn P T then μ.prob T / μ.probEvent (InducesTreeOn P) else 0 with hcμ
  refine detProb_closed cμ fun δ hδ => ?_
  -- a sequence of λ-uniform approximants
  choose y ν hν hclose using fun j : ℕ => hμ (1 / ((j:ℝ) + 1)) (by positivity)
  have hconv : ∀ T, Tendsto (fun j => (ν j).prob T) atTop (𝓝 (μ.prob T)) := by
    intro T
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have h1 := hclose j T
    have h3 : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
    linarith
  have hevt : ∀ j, (ν j).probEvent (InducesTreeOn P) =
      ∑ T, (if InducesTreeOn P T then (ν j).prob T else 0) := by
    intro j; unfold TreeDist.probEvent; rw [sum_filter]
  have hmevt : μ.probEvent (InducesTreeOn P) =
      ∑ T, (if InducesTreeOn P T then μ.prob T else 0) := by
    unfold TreeDist.probEvent; rw [sum_filter]
  have hA : Tendsto (fun j => (ν j).probEvent (InducesTreeOn P)) atTop
      (𝓝 (μ.probEvent (InducesTreeOn P))) := by
    simp_rw [hevt, hmevt]
    exact tendsto_finsetSum _ fun T _ => by
      split
      · exact hconv T
      · exact tendsto_const_nhds
  have hcj : ∀ T, Tendsto (fun j => if InducesTreeOn P T then
      (ν j).prob T / (ν j).probEvent (InducesTreeOn P) else 0) atTop (𝓝 (cμ T)) := by
    intro T
    simp only [hcμ]
    split
    · exact (hconv T).div hA hp.ne'
    · exact tendsto_const_nhds
  have hev : ∀ᶠ j in atTop, ∀ T, |(if InducesTreeOn P T then
      (ν j).prob T / (ν j).probEvent (InducesTreeOn P) else 0) - cμ T| < δ := by
    rw [eventually_all]
    intro T
    have := (Metric.tendsto_nhds.mp (hcj T)) δ hδ
    exact this.mono fun j hj => by rwa [Real.dist_eq] at hj
  have hev2 : ∀ᶠ j in atTop, 0 < (ν j).probEvent (InducesTreeOn P) :=
    hA.eventually (lt_mem_nhds hp)
  obtain ⟨j, hj, hjpos⟩ := (hev.and hev2).exists
  refine ⟨_, ?_, fun T => (hj T).le⟩
  -- the conditioned λ-uniform approximant is determinantal
  obtain ⟨lam, hlam, Z, hZ, hprob⟩ := hν j
  have hfull : ∀ T, (ν j).prob T =
      Z⁻¹ * (if IsSpanningTree (k+1) T then ∏ e ∈ T, lam e else 0) := by
    intro T
    by_cases hst : IsSpanningTree (k+1) T
    · rw [if_pos hst, hprob T hst, div_eq_inv_mul]
    · rw [if_neg hst, mul_zero]
      by_contra hc
      exact hst ((ν j).support_spanningTree T hc)
  have hcond : ∀ T, (if InducesTreeOn P T then (ν j).prob T else 0) =
      Z⁻¹ * (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0) := by
    intro T
    by_cases hA : InducesTreeOn P T
    · rw [if_pos hA, if_pos hA, hfull T, if_pos hA.1]
    · rw [if_neg hA, if_neg hA, mul_zero]
  have hWA : 0 < ∑ T, (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0) := by
    have h1 : (ν j).probEvent (InducesTreeOn P) =
        Z⁻¹ * ∑ T, (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0) := by
      rw [hevt, mul_sum]; exact sum_congr rfl fun T _ => hcond T
    rw [h1] at hjpos
    exact pos_of_mul_pos_right hjpos (inv_pos.mpr hZ).le
  have hD := detProb_cond_weights k P hP' lam hlam hWA
  have hfun : (fun T => (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0) /
      ∑ T, (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0)) =
      fun T => if InducesTreeOn P T then (ν j).prob T / (ν j).probEvent (InducesTreeOn P)
        else 0 := by
    funext T
    have h1 : (ν j).probEvent (InducesTreeOn P) =
        Z⁻¹ * ∑ T, (if InducesTreeOn P T then ∏ e ∈ T, lam e else 0) := by
      rw [hevt, mul_sum]; exact sum_congr rfl fun T _ => hcond T
    by_cases hA : InducesTreeOn P T
    · rw [if_pos hA, if_pos hA, h1, hfull T, if_pos hA.1]
      field_simp
    · rw [if_neg hA, if_neg hA, zero_div]
  rwa [hfun] at hD

end Reservations.Exterior.Spectral
