import RecursiveTSP.Pairs
import RecursiveTSP.Threshold

/-!
# Cost of the graph with paired links

This file proves the local numerical bounds for a Kruskal step and a
pair-removal step. The threshold data specify how the components partition
the LP masses and the high links, including the cut identity at each
removal. Summing the bounds cancels all nonroot excesses. The finite
integration step uses the actual LP coordinates, the multiset of all
purchased links, and the open-left, closed-right price intervals.

The price hierarchy supplies the threshold data. The cost bound is a
conclusion of these lemmas.
-/

noncomputable section

namespace RecursiveTSP.Pricing
open Finset TSPGap

variable {n m : ℕ} {c x : Sym2 (Fin n) → ℝ} {p : Fin m → Price.Removal}

/-- A Kruskal step, with k components below the threshold. -/
structure KruskalStep where
  k : ℕ
  excess : ℝ
  high : ℝ
  k_pos : 1 ≤ k
  mass : 0 ≤ high
  cuts : 2 ≤ k → 2 * (k : ℝ) ≤ 2 + excess + 2 * high

theorem KruskalStep.estimate (r : KruskalStep) :
    (r.k : ℝ) - 1 ≤ r.high + max r.excess 0 / 2 := by
  by_cases h : 2 ≤ r.k
  · linarith only [r.cuts h, le_max_left r.excess (0 : ℝ)]
  have hk : r.k = 1 := by have := r.k_pos; omega
  rw [hk, Nat.cast_one]
  linarith only [r.mass, le_max_right r.excess (0 : ℝ)]

/-- Data for one ordered pair at a fixed threshold. The three low masses
are on UV, U-to-components, and V-to-components, respectively. All other
cross-component labels of the partition are high. -/
structure PairStep where
  h : ℕ
  excess : ℝ
  child : ℝ
  eU : ℝ
  eV : ℝ
  high : ℝ
  uv : ℝ
  u : ℝ
  v : ℝ
  lowUV : ℕ
  lowOther : ℕ

namespace PairStep

variable (r : PairStep)

/-- The cut identity, incidence bounds, and use of cheapest attachments. -/
structure Valid (q : Price.Removal) : Prop where
  hu : 0 ≤ r.eU
  hv : 0 ≤ r.eV
  excess_sum : r.eU + r.eV = q.e
  cut : r.child / 2 - r.excess / 2 =
    r.high + r.uv + r.u + r.v - (r.h + 1 : ℝ) - q.e / 2
  mate : r.uv ≤ q.z
  left : r.u ≤ 2 + r.eU - q.z
  right : r.v ≤ 2 + r.eV - q.z
  cheapest : 0 < r.uv → 1 ≤ r.lowUV
  preferred : 0 < r.v → 1 ≤ r.lowOther

def count : ℝ := (r.h : ℝ) + 1 - r.lowUV - r.lowOther

/-- Subtract the low attachments before paying the threshold error. -/
theorem estimate {q : Price.Removal} (v : r.Valid q) :
    r.count + r.child / 2 ≤
      r.high + max r.excess 0 / 2 + (q.omega + q.rate) := by
  have hz : q.z ≤ 1 := by linarith only [q.test, q.he, q.hb]
  have huv : r.uv ≤ r.lowUV := by
    by_cases h : 0 < r.uv
    · have h1 : (1 : ℝ) ≤ r.lowUV := by exact_mod_cast v.cheapest h
      exact v.mate.trans (hz.trans h1)
    · exact (le_of_not_gt h).trans (Nat.cast_nonneg _)
  have hv : r.v - r.lowOther ≤ 1 + r.eV - q.z := by
    by_cases h : 0 < r.v
    · have h1 : (1 : ℝ) ≤ r.lowOther := by exact_mod_cast v.preferred h
      linarith only [v.right, h1]
    · linarith only [h, hz, v.hv, Nat.cast_nonneg (α := ℝ) r.lowOther]
  unfold count Price.Removal.omega Price.Removal.rate
  linarith only [huv, v.left, hv, v.excess_sum, v.cut, le_max_left r.excess (0 : ℝ)]

end PairStep

/-- Sites charge exactly their own price intervals. -/
def active (p : Fin m → Price.Removal) (t : ℝ) : Finset (Fin m) :=
  univ.filter fun i => (p i).s < t ∧ t ≤ 1.0046 * (p i).s

/-- The multiplicity of each purchased label is retained. -/
def highCount (c : Sym2 (Fin n) → ℝ) (M : Edges n) (t : ℝ) : ℝ :=
  Multiset.card (M.filter fun e => t ≤ c e)

/-- At a threshold, the higher regions use `external` links and the
current regions have total positive cut excess `roots`. Internal component
excesses appear once as a child and once as a parent or Kruskal leaf. -/
structure ThresholdSplit (M : Edges n) (c x : Sym2 (Fin n) → ℝ)
    (p : Fin m → Price.Removal) (t : ℝ) where
  k : ℕ
  leaf : Fin k → KruskalStep
  site : Fin m → PairStep
  valid : ∀ i ∈ active p t, (site i).Valid (p i)
  external : ℝ
  roots : ℝ
  count : highCount c M t = external + (∑ j, ((leaf j).k - 1 : ℝ)) +
    ∑ i ∈ active p t, (site i).count
  mass : external + roots / 2 + (∑ j, (leaf j).high) +
    (∑ i ∈ active p t, (site i).high) ≤ ∑ e ∈ levelSet c t, x e
  telescope : roots + (∑ i ∈ active p t, (site i).child) =
    (∑ j, max (leaf j).excess 0) + ∑ i ∈ active p t, max (site i).excess 0

theorem ThresholdSplit.high_bound {M : Edges n} {t : ℝ} (u : ThresholdSplit M c x p t) :
    highCount c M t ≤ (∑ e ∈ levelSet c t, x e) +
      ∑ i ∈ active p t, ((p i).omega + (p i).rate) := by
  have hl := Finset.sum_le_sum (s := univ) fun j _ => (u.leaf j).estimate
  have hp := Finset.sum_le_sum (s := active p t) fun i hi => (u.site i).estimate (u.valid i hi)
  rw [sum_add_distrib, ← sum_div] at hl
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div] at hp
  linarith only [hl, hp, u.count, u.mass, u.telescope]

/-- Layer sum for a multigraph, including repeated labels. -/
theorem layer_copies {S : Finset ℝ} {w : ℝ → ℝ}
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = s)
    (hc : ∀ e, c e ∈ S) (M : Edges n) :
    (∑ t ∈ S, w t * highCount c M t) = cost c M := by
  induction M using Multiset.induction_on with
  | empty => simp [cost, highCount]
  | cons e M ih =>
    have hstep (t : ℝ) : w t * highCount c (e ::ₘ M) t =
        (if t ≤ c e then w t else 0) + w t * highCount c M t := by
      simp only [highCount, Multiset.filter_cons]
      split_ifs <;> simp
      ring
    simp_rw [hstep]
    rw [sum_add_distrib, hs (c e) (hc e), ih]
    simp [cost]

/-- All levels of a single site have total width exactly ρ times its floor. -/
theorem active_width {S : Finset ℝ} {w : ℝ → ℝ}
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = s)
    (q : Price.Removal) (hlo : q.s ∈ S) (hhi : 1.0046 * q.s ∈ S) :
    (∑ t ∈ S, if q.s < t ∧ t ≤ 1.0046 * q.s then w t else 0) = 0.0046 * q.s := by
  have h (t : ℝ) : (if q.s < t ∧ t ≤ 1.0046 * q.s then w t else 0) =
      (if t ≤ 1.0046 * q.s then w t else 0) - (if t ≤ q.s then w t else 0) := by
    by_cases h : t ≤ q.s
    · have ht : t ≤ 1.0046 * q.s := by linarith only [h, q.hs]
      simp [h, ht, not_lt.mpr h]
    · have ht := lt_of_not_ge h
      simp [h, ht]
  simp_rw [h]
  rw [sum_sub_distrib, hs _ hhi, hs _ hlo]
  ring

theorem layer_charges {S : Finset ℝ} {w : ℝ → ℝ}
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = s)
    (hlo : ∀ i, (p i).s ∈ S) (hhi : ∀ i, 1.0046 * (p i).s ∈ S) :
    (∑ t ∈ S, w t * ∑ i ∈ active p t, ((p i).omega + (p i).rate)) =
      0.0046 * ∑ i, (p i).s * ((p i).omega + (p i).rate) := by
  simp only [active, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = (∑ t ∈ S, if (p i).s < t ∧ t ≤ 1.0046 * (p i).s then w t else 0) *
          ((p i).omega + (p i).rate) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro t _
      split_ifs <;> simp
    _ = _ := by rw [active_width hs _ (hlo i) (hhi i), mul_assoc]

/-- The graph cost bound (11). No perturbed LP, rationality
assumption, rounding, or distributional approximation is used. -/
theorem graph_cost_of_high (hc : IsMetric c) (M : Edges n)
    (levels : ∀ t : ℝ, 0 < t → highCount c M t ≤ (∑ e ∈ levelSet c t, x e) +
      ∑ i ∈ active p t, ((p i).omega + (p i).rate)) :
    cost c M ≤ lpCost c x +
      0.0046 * ∑ i, (p i).s * ((p i).omega + (p i).rate) := by
  let S := (univ.image c ∪ univ.image (fun i => (p i).s)) ∪
    univ.image (fun i => 1.0046 * (p i).s)
  have hS : ∀ s ∈ S, 0 ≤ s := by
    intro s hs
    simp only [S, mem_union, mem_image, mem_univ, true_and] at hs
    rcases hs with (⟨e,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
    · exact hc.nonneg e
    · exact (p i).hs
    · exact mul_nonneg (by norm_num) (p i).hs
  obtain ⟨w, hw, hs⟩ := Price.finite_layers S hS
  have hC : ∀ e, c e ∈ S := fun e =>
    mem_union_left _ (mem_union_left _ (mem_image_of_mem c (mem_univ e)))
  have hlo : ∀ i, (p i).s ∈ S := fun i =>
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have hhi : ∀ i, 1.0046 * (p i).s ∈ S := fun i =>
    mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have hlevel (t) (ht : t ∈ S) : w t * highCount c M t ≤
      w t * ((∑ e ∈ levelSet c t, x e) + ∑ i ∈ active p t, ((p i).omega + (p i).rate)) := by
    rcases (hS t ht).eq_or_lt with h0 | hpos
    · subst t
      have hw0 := hs 0 ht
      have hzero : w 0 = 0 := by
        rw [sum_eq_single_of_mem 0 ht] at hw0
        · simpa using hw0
        · intro s h hs'
          rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne (hS s h) (Ne.symm hs')))]
      simp [hzero]
    · exact mul_le_mul_of_nonneg_left (levels t hpos) (hw t ht)
  have h := sum_le_sum hlevel
  simp only [mul_add] at h
  rw [sum_add_distrib] at h
  rw [layer_copies hs hC, layer_charges hs hlo hhi] at h
  unfold levelSet at h
  rw [Price.layer_sum hs (fun e _ => hC e) x] at h
  exact h

theorem graph_cost (hc : IsMetric c) (M : Edges n)
    (levels : ∀ t : ℝ, 0 < t → Nonempty (ThresholdSplit M c x p t)) :
    cost c M ≤ lpCost c x +
      0.0046 * ∑ i, (p i).s * ((p i).omega + (p i).rate) :=
  graph_cost_of_high hc M (fun t ht => (Classical.choice (levels t ht)).high_bound)

/-- A collection of pairs whose price claims can be checked threshold by
threshold. -/
structure LayeredPlan (c x : Sym2 (Fin n) → ℝ) (p : Fin m → Price.Removal)
    extends PairGeometry c x p where
  levels : ∀ t : ℝ, 0 < t → Nonempty
    (ThresholdSplit (G + copies univ a + copies univ b) c x p t)

def LayeredPlan.toPlan (P : LayeredPlan c x p) (hc : IsMetric c) : PairPlan c x p where
  toPairGeometry := P.toPairGeometry
  cost_bound := graph_cost hc _ P.levels

theorem LayeredPlan.tour (P : LayeredPlan c x p) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ 3 / 2 * lpCost c x - ∑ i, (p i).gain :=
  (P.toPlan hc).tour hn hc hx

end RecursiveTSP.Pricing
