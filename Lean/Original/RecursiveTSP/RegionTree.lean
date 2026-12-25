import RecursiveTSP.RegionLaw

/-!
# From the sampled tree to the tested-region inequality

The candidates can be any disjoint collection of children obeying the
two LP cut tests. Each conditional random variable is defined by an
actual edge count. No moments or probabilities are supplied as inputs.
-/

noncomputable section
namespace RecursiveTSP.RegionScore
open Finset TSPGap

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {μ : TreeDist n x} {P U V : Finset (Fin n)}

def inner (P U : Finset (Fin n)) := betweenEdges U (P \ U)
def outer (P U : Finset (Fin n)) := betweenEdges U Pᶜ
def count (F T : Edges n) := (T ∩ F).card

theorem tested_of_restriction {e₀ : RootEdge n} (hx : IsRestrictedLP e₀ x)
    (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hroot : AvoidsRootEdge e₀ P)
    (he : cutSum x P < 4) : Tested μ P := by
  have hne : P ≠ univ := fun h => hroot.1 (by rw [h]; exact mem_univ _)
  exact ⟨hμ, hp, fun _ hv => hx.degree_of_mem hroot hv, hx.cut_lower P hp hne hroot, he⟩

/-- The candidate conditions relevant to the probabilistic estimate. -/
structure Child (x : Sym2 (Fin n) → ℝ) (P U : Finset (Fin n)) : Prop where
  sub : U ⊆ P
  degree : cutSum x U ≤ 2.2
  exterior : pairSum x U Pᶜ ≤ 0.8

theorem outer_cut (hs : U ⊆ P) : outer P U ⊆ cutEdges P := by
  intro f hf
  obtain ⟨_, u, hu, v, hv, he⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_univ _, u, hs hu, v, hv, he⟩

theorem inner_inside (hs : U ⊆ P) : inner P U ⊆ internalEdges P := by
  intro f hf
  obtain ⟨_, u, hu, v, hv, rfl⟩ := mem_filter.mp hf
  rw [mem_internalEdges_pair]
  exact ⟨fun he => (mem_sdiff.mp hv).2 (he ▸ hu), hs hu, (mem_sdiff.mp hv).1⟩

theorem cut_outside (P : Finset (Fin n)) : cutEdges P ⊆ (internalEdges P)ᶜ := by
  intro f hf
  obtain ⟨_, u, hu, v, hv, rfl⟩ := mem_filter.mp hf
  exact mem_compl.mpr fun hm => (mem_compl.mp hv) (mem_internalEdges_pair.mp hm).2.2

theorem outer_mean (μ : TreeDist n x) (hs : U ⊆ P) :
    expCard μ.prob (outer P U) = pairSum x U Pᶜ :=
  expCard_prob_betweenEdges μ
    (disjoint_left.mpr fun _ hu hv => (mem_compl.mp hv) (hs hu))

theorem inner_mean (μ : TreeDist n x) (hs : U ⊆ P) :
    expCard μ.prob (inner P U) = cutSum x U - pairSum x U Pᶜ := by
  have he : Uᶜ = (P \ U) ∪ Pᶜ := by
    ext v
    have h : v ∈ U → v ∈ P := fun hv => hs hv
    simp only [mem_compl,mem_union,mem_sdiff]
    tauto
  have hd : Disjoint (P \ U) Pᶜ :=
    disjoint_left.mpr fun _ hu hv => (mem_compl.mp hv) (mem_sdiff.mp hu).1
  rw [inner,expCard_prob_betweenEdges μ disjoint_sdiff_self_right,cutSum_eq_pairSum,he,
    pairSum_union_right x U hd, add_sub_cancel_right]

private theorem inner_count_eq {F T T' : Edges n}
    (hF : F ⊆ internalEdges P) (he : insidePart P T = insidePart P T') :
    count F T = count F T' := by
  have aux (R : Edges n) : R ∩ F = insidePart P R ∩ F := by
    ext f
    rw [mem_inter,mem_inter,mem_insidePart]
    exact ⟨fun h => ⟨⟨h.1,(mem_internalEdges.mp (hF h.2)).2⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
  rw [count,count,aux T,aux T',he]

private theorem outer_count_eq {F T T' : Edges n}
    (hF : F ⊆ cutEdges P) (he : outsidePart P T = outsidePart P T') :
    count F T = count F T' := by
  have aux (R : Edges n) : R ∩ F = outsidePart P R ∩ F := by
    ext f
    rw [mem_inter,mem_inter,mem_outsidePart]
    refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
    obtain ⟨_, u, hu, v, hv, he⟩ := mem_filter.mp (hF h.2)
    rw [he]
    exact fun h => (mem_compl.mp hv) (h v (Sym2.mem_mk_right u v))
  rw [count,count,aux T,aux T',he]

namespace Tested
variable (h : Tested μ P)
include h

theorem mean_total : avg (cond μ P) (fun T => (count (cutEdges P) T : ℝ)) ≤
    2 + excess x P := by
  have hi := (h.outside_mean (cut_outside P)).2
  rw [expCard_prob_cutEdges] at hi
  change expCard (cond μ P) (cutEdges P) ≤ _
  unfold excess
  linarith

/-- One candidate built directly from the split tree law. -/
def candidate (u : Child x P U) :
    Candidate (cond μ P) (count (cutEdges P)) (excess x P) where
  b := pairSum x U Pᶜ
  ξ := pairSum x U Pᶜ - expCard (cond μ P) (outer P U)
  inside := count (inner P U)
  outside := count (outer P U)
  low := by
    rw [← outer_mean μ u.sub]
    exact expCard_nonneg μ.weightNonneg _
  high := u.exterior
  loss := by
    rw [← outer_mean μ u.sub]
    exact sub_nonneg.mpr (h.outside_mean ((outer_cut u.sub).trans (cut_outside P))).2
  upper := fun _ => card_le_card (inter_subset_inter Subset.rfl (outer_cut u.sub))
  internal := by
    have hm := h.inside_mean (inner_inside u.sub)
    rw [inner_mean μ u.sub] at hm
    change expCard (cond μ P) (inner P U) ≤ _
    linarith only [hm,u.degree]
  external := by rw [sub_sub_cancel]; rfl
  spectrum := by
    rw [sub_sub_cancel]
    exact spectrum_of_stable h.stable h.normalized (outer P U)
  negative := nested_counts h.stable h.normalized.total (outer_cut u.sub)
  independent := by
    apply h.independent
    · intro T T' he
      dsimp only
      rw [inner_count_eq (inner_inside u.sub) he]
    · intro T T' he
      dsimp only
      rw [outer_count_eq (outer_cut u.sub) he, outer_count_eq (Subset.rfl : cutEdges P ⊆ _) he]

end Tested

variable {ι : Type*} [Fintype ι] {C : ι → Finset (Fin n)}

private theorem outer_separated (hc : ∀ i, Child x P (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
    (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => outer P (C i)) := by
  intro i _ j _ hne
  refine disjoint_left.mpr fun f hi hj => ?_
  obtain ⟨_,u,hu,v,hv,he⟩ := mem_filter.mp hi
  obtain ⟨_,a,ha,b,hb,hf⟩ := mem_filter.mp hj
  rcases Sym2.eq_iff.mp (he.symm.trans hf) with h | h
  · exact disjoint_left.mp (hd hne) (h.1 ▸ hu) ha
  · exact (mem_compl.mp hb) ((hc i).sub (h.1.symm ▸ hu))

private theorem outer_subset (hc : ∀ i, Child x P (C i)) :
    (univ.biUnion fun i => outer P (C i)) ⊆ cutEdges P := by
  intro f hf
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hf
  exact outer_cut (hc i).sub hi

private theorem sum_outer (hc : ∀ i, Child x P (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (w : Edges n → ℝ) :
    expCard w (univ.biUnion fun i => outer P (C i)) = ∑ i, expCard w (outer P (C i)) := by
  rw [expCard_eq_sum_marginal, sum_biUnion (outer_separated hc hd)]
  exact sum_congr rfl fun i _ => (expCard_eq_sum_marginal w _).symm

/-- The normalized credit of equation (10) before conditioning is imposed. -/
def realized (x : Sym2 (Fin n) → ℝ) (P : Finset (Fin n)) (C : ι → Finset (Fin n))
    (T : Edges n) : ℝ :=
  ∑ i, score (pairSum x (C i) Pᶜ) (count (inner P (C i)) T) *
    (hit (count (outer P (C i)) T) / count (cutEdges P) T)

theorem outer_count_sum (hc : ∀ i, Child x P (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (T : Edges n) :
    (∑ i, count (outer P (C i)) T) ≤ count (cutEdges P) T := by
  let D := fun i => T ∩ outer P (C i)
  have hpair : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint D := by
    intro i hi j hj hne
    exact Disjoint.mono inter_subset_right inter_subset_right
      (outer_separated hc hd hi hj hne)
  have hsub : univ.biUnion D ⊆ T ∩ cutEdges P := by
    intro f hf
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hf
    exact mem_inter.mpr ⟨(mem_inter.mp hi).1, outer_cut (hc i).sub (mem_inter.mp hi).2⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hpair] at hcard
  exact hcard

theorem total_loss (h : Tested μ P) (hc : ∀ i, Child x P (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
    (∑ i, (h.candidate (hc i)).ξ) ≤ excess x P / 2 := by
  have sub := (outer_subset hc).trans (cut_outside P)
  have hl := (h.outside_mean sub).1
  rw [sum_outer hc hd, sum_outer hc hd] at hl
  change (∑ i, (pairSum x (C i) Pᶜ - expCard (cond μ P) (outer P (C i)))) ≤ _
  rw [sum_sub_distrib, sum_congr rfl (fun i _ => (outer_mean μ (hc i).sub).symm)]
  linarith only [hl]

theorem total_exterior (μ : TreeDist n x) (hc : ∀ i, Child x P (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
    (∑ i, pairSum x (C i) Pᶜ) ≤ 2 + excess x P := by
  have ht := expCard_mono μ.weightNonneg (outer_subset hc)
  rw [sum_outer hc hd, expCard_prob_cutEdges] at ht
  rw [sum_congr rfl (fun i _ => (outer_mean μ (hc i).sub).symm)]
  unfold excess
  linarith

theorem select_realized (h : Tested μ P) (hc : ∀ i, Child x P (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (T : Edges n)
    (ht : 0 < realized x P C T) :
    ∃ i, count (outer P (C i)) T = 1 ∧
      realized x P C T ≤ score (pairSum x (C i) Pᶜ) (count (inner P (C i)) T) :=
  exists_proposal (fun i => h.candidate (hc i)) T (outer_count_sum hc hd T) ht

/-- A genuine tree-distribution version of the tested-region inequality. -/
theorem tree_merge_test (h : Tested μ P) (hc : ∀ i, Child x P (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
    (1-excess x P/2) * ((∑ i, min (pairSum x (C i) Pᶜ) 0.013)-excess x P/2) ≤
      9*(3+excess x P)*eventInt μ.prob (InducesTreeOn P) (realized x P C) := by
  apply merge_test (fun i => h.candidate (hc i)) h.normalized.nonneg h.normalized.total
    h.nonneg h.small h.mean_total (total_loss h hc hd) h.probability
  rw [h.integral,mul_comm]
  exact le_rfl

/-- Lemma 4.1 at one root-free tested region, in original LP mass units. -/
theorem tree_merge_charge (h : Tested μ P) (hc : ∀ i, Child x P (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
    (∑ i, min (pairSum x (C i) Pᶜ) 0.013) ≤
      32*eventInt μ.prob (InducesTreeOn P) (realized x P C) + Price.phi (excess x P) := by
  apply merge_charge (fun i => h.candidate (hc i)) h.normalized.nonneg h.normalized.total
    h.nonneg h.small h.mean_total (total_loss h hc hd) (total_exterior μ hc hd) h.probability
  rw [h.integral,mul_comm]
  exact le_rfl

end RecursiveTSP.RegionScore
