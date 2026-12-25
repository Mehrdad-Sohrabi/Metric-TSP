import RecursiveTSP.Retention
import RecursiveTSP.Baseline
import TSPGap.SubtreeProbability

/-!
# Reference-tree tests from actual LP cut bounds

The witnesses are two root-free sets split by the shore, with disjoint
interfaces. If a tree realizes both internal ranks, it crosses the shore
at least twice. This gives the retention probability without independence
between the internal connectivity tests.
-/
noncomputable section
namespace RecursiveTSP.Retention
open Finset TSPGap
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {o : RootEdge n}
    {S D : Finset (Fin n)} {R : Labels n}

/-- Interface of D across S. -/
def interface (D S : Finset (Fin n)) : Labels n := betweenEdges (D \ S) (D ∩ S)

/-- The tree reaches the maximum possible internal rank on D. -/
def full (D : Finset (Fin n)) (R : Labels n) : Prop :=
  (internalEdges D ∩ R).card + 1 = D.card

/-- D meets both sides of S and avoids the two root copies. -/
structure SplitWitness (o : RootEdge n) (S D : Finset (Fin n)) : Prop where
  first : (D \ S).Nonempty
  second : (D ∩ S).Nonempty
  avoid : AvoidsRootEdge o D

theorem SplitWitness.nonempty (h : SplitWitness o S D) : D.Nonempty :=
  h.second.mono inter_subset_left

theorem interface_subset (D S : Finset (Fin n)) : interface D S ⊆ cutEdges S := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_betweenEdges_pair.mp he with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact mem_cutEdges_pair.mpr (.inr ⟨(mem_inter.mp hb).2, (mem_sdiff.mp ha).2⟩)
    · exact mem_cutEdges_pair.mpr (.inl ⟨(mem_inter.mp ha).2, (mem_sdiff.mp hb).2⟩)

/-- A connected internal tree must use its interface. -/
theorem SplitWitness.cross (h : SplitWitness o S D) (hR : IsSpanningTree n R)
    (hr : full D R) : 1 ≤ (interface D S ∩ R).card := by
  have hd : Disjoint (D \ S) (D ∩ S) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2
  have hsum := card_internal_union_inter hd R
  rw [sdiff_union_inter] at hsum
  have h1 := card_internal_inter_add_one_le hR h.first
  have h2 := card_internal_inter_add_one_le hR h.second
  have hc := card_inter_add_card_sdiff D S
  unfold full at hr
  unfold interface
  omega

/-- The rank-deficiency test follows from KKO's counting form of Lemma 2.11. -/
theorem failure_of_excess (hx : x ∈ subtourLP n) (ν : TreeDist n (o.restrict x))
    (hne : D.Nonempty) (ha : AvoidsRootEdge o D) :
    ν.probEvent (fun R => ¬ full D R) ≤ (cutSum x D - 2) / 2 := by
  have hn : D ≠ univ := fun he => ha.1 (he.symm ▸ mem_univ _)
  have h := prob_internal_card hx ν ha
    (show IsNearMinCut x (cutSum x D - 2) D from ⟨hne, hn, by linarith⟩)
  change 1 - _ ≤ ν.probEvent (full D) at h
  rw [ν.probEvent_not (full D)]
  linarith

/-- A tree crosses every nontrivial shore. -/
theorem tree_cross (hR : IsSpanningTree n R) {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S) :
    1 ≤ (cutEdges S ∩ R).card := by
  obtain ⟨p⟩ := hR.2.2.preconnected u v
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {w | w ∈ S} hu hv
  exact card_pos.mpr ⟨s(d.fst,d.snd), mem_inter.mpr
    ⟨mem_cutEdges_pair.mpr (Or.inl ⟨h1,h2⟩), d.adj.1⟩⟩

/-- The reference law need only keep the marginals on root-free internal
edges. It can delete a unit of incidence at one of the root copies. -/
structure ReferenceMarginal (x y : Sym2 (Fin n) → ℝ) (o : RootEdge n) : Prop where
  dominated : ∀ e ∈ edgeFinset n, y e ≤ x e
  inside : ∀ D, AvoidsRootEdge o D → ∀ e ∈ internalEdges D, y e = x e

variable {y : Sym2 (Fin n) → ℝ}

/-- Rank-deficiency probability for a general reference law. -/
theorem ReferenceMarginal.failure (h : ReferenceMarginal x y o)
    (hx : x ∈ subtourLP n) (ν : TreeDist n y) (hne : D.Nonempty) (ha : AvoidsRootEdge o D) :
    ν.probEvent (fun R => ¬ full D R) ≤ (cutSum x D - 2) / 2 := by
  have hsize : 1 ≤ D.card := card_pos.mpr hne
  have hm : ν.expectedCard (internalEdges D) = (D.card : ℝ) - cutSum x D/2 := by
    rw [ν.expectedCard_eq_sum (internalEdges_subset_edgeFinset D), sum_congr rfl (h.inside D ha)]
    exact sum_insideEdges_eq hx D
  have htop := ν.probEvent_card_eq_of_expected (F := internalEdges D)
    (m := D.card-1) (δ := (cutSum x D - 2)/2)
    (fun T hT => by
      have hc := card_internal_inter_add_one_le (ν.support_spanningTree T hT) hne
      omega)
    (by rw [hm, Nat.cast_sub hsize, Nat.cast_one]; linarith)
  have hi : ν.probEvent (fun T => (internalEdges D ∩ T).card = D.card-1) =
      ν.probEvent (full D) := ν.probEvent_congr fun T => by unfold full; omega
  rw [hi] at htop
  rw [ν.probEvent_not (full D)]
  linarith

/-- The extra tests allow the set K and up to four extremal shores in the
larger-witness cases. Their excess budget is a + 4γ. -/
structure Witnesses (x : Sym2 (Fin n) → ℝ) (o : RootEdge n) (S : Finset (Fin n)) where
  D₁ : Finset (Fin n)
  D₂ : Finset (Fin n)
  extraSets : Finset (Finset (Fin n))
  avoids : AvoidsRootEdge o S
  small : cutSum x S ≤ 2.00025
  first : SplitWitness o S D₁
  second : SplitWitness o S D₂
  separate : Disjoint (interface D₁ S) (interface D₂ S)
  mainBudget : (cutSum x D₁ - 2) + (cutSum x D₂ - 2) ≤ 0.017 + 0.00025
  extraTests : ∀ D ∈ extraSets, D.Nonempty ∧ AvoidsRootEdge o D
  extraBudget : (∑ D ∈ extraSets, (cutSum x D - 2)) ≤ 0.017 + 4*0.003

namespace Witnesses
variable (w : Witnesses x o S)

def mainFail (R : Labels n) : Prop := ¬ full w.D₁ R ∨ ¬ full w.D₂ R

def extraFail (R : Labels n) : Prop := ∃ D ∈ w.extraSets, ¬ full D R

def retain (R : Labels n) : Prop :=
  (cutEdges S ∩ R).card = 2 ∧ ¬ w.mainFail R ∧ ¬ w.extraFail R

theorem two_crossings (hR : IsSpanningTree n R) (h : ¬ w.mainFail R) :
    2 ≤ (cutEdges S ∩ R).card := by
  have h₁ := w.first.cross hR (Classical.byContradiction fun hn => h (Or.inl hn))
  have h₂ := w.second.cross hR (Classical.byContradiction fun hn => h (Or.inr hn))
  have hd : Disjoint (interface w.D₁ S ∩ R) (interface w.D₂ S ∩ R) :=
    Disjoint.mono inter_subset_left inter_subset_left w.separate
  have hs := card_le_card (union_subset
    (inter_subset_inter (interface_subset w.D₁ S) (Subset.refl R))
    (inter_subset_inter (interface_subset w.D₂ S) (Subset.refl R)))
  rw [card_union_of_disjoint hd] at hs
  omega

theorem main_failure (hx : x ∈ subtourLP n) (ν : TreeDist n y)
    (hy : ReferenceMarginal x y o) :
    ν.probEvent w.mainFail ≤ (0.017 + 0.00025)/2 := by
  refine (ν.probEvent_or_le (fun R => ¬ full w.D₁ R) (fun R => ¬ full w.D₂ R)).trans ?_
  linarith only [hy.failure hx ν w.first.nonempty w.first.avoid,
    hy.failure hx ν w.second.nonempty w.second.avoid, w.mainBudget]

theorem extra_failure (hx : x ∈ subtourLP n) (ν : TreeDist n y)
    (hy : ReferenceMarginal x y o) :
    ν.probEvent w.extraFail ≤ (0.017 + 4*0.003)/2 := by
  refine (ν.probEvent_exists_le w.extraSets (fun D R => ¬ full D R)).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right w.extraBudget (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_div]
  exact sum_le_sum fun D hD =>
    hy.failure hx ν (w.extraTests D hD).1 (w.extraTests D hD).2

open Classical in
theorem indicator_inequality (hR : IsSpanningTree n R) :
    (3 : ℝ) ≤ ((cutEdges S ∩ R).card : ℝ) + (if w.mainFail R then 2 else 0) +
      (if w.extraFail R then 1 else 0) + (if w.retain R then 1 else 0) := by
  obtain ⟨u,hu⟩ := w.first.second
  have h1 : (1 : ℝ) ≤ (cutEdges S ∩ R).card := by
    exact_mod_cast tree_cross hR (mem_inter.mp hu).2 w.avoids.1
  by_cases hm : w.mainFail R
  · rw [ite_eq_left hm]
    split <;> split <;> linarith
  have hn := w.two_crossings hR hm
  have h2 : (2 : ℝ) ≤ (cutEdges S ∩ R).card := by exact_mod_cast hn
  rw [ite_eq_right hm]
  by_cases he : w.extraFail R
  · rw [ite_eq_left he]
    split <;> linarith
  rw [ite_eq_right he]
  by_cases htwo : (cutEdges S ∩ R).card = 2
  · rw [ite_eq_left (show w.retain R from ⟨htwo, hm, he⟩)]
    linarith
  · have h3 : (3 : ℝ) ≤ (cutEdges S ∩ R).card := by
      exact_mod_cast (show 3 ≤ (cutEdges S ∩ R).card by omega)
    split <;> linarith

/-- The retention probability 0.968 using actual spanning-tree marginals. -/
theorem retained_under (hx : x ∈ subtourLP n) (ν : TreeDist n y)
    (hy : ReferenceMarginal x y o) :
    0.968 ≤ ν.probEvent w.retain := by
  classical
  have h := avg_mono ν (fun R hR => w.indicator_inequality (ν.support_spanningTree R hR))
  have hm : ν.expect (fun R => ((cutEdges S ∩ R).card : ℝ)) ≤ cutSum x S := by
    change ν.expectedCard (cutEdges S) ≤ _
    rw [ν.expectedCard_eq_sum (cutEdges_subset_edgeFinset'' S)]
    exact sum_le_sum fun e he => hy.dominated e (cutEdges_subset_edgeFinset'' S he)
  rw [ν.expect_const, ν.expect_add, ν.expect_add, ν.expect_add,
    ν.expect_indicator w.mainFail, ν.expect_indicator w.extraFail, ν.expect_indicator w.retain] at h
  linarith only [w.main_failure hx ν hy, w.extra_failure hx ν hy, w.small, h, hm]

/-- The ordinary split-tree law is allowed as a special case. -/
theorem retained_probability (hx : x ∈ subtourLP n) (ν : TreeDist n (o.restrict x)) :
    0.968 ≤ ν.probEvent w.retain := by
  refine w.retained_under hx ν ⟨?_, ?_⟩
  · intro e _
    by_cases h : e = o.edge
    · subst e; simpa [RootEdge.restrict] using hx.1 o.edge
    simp [RootEdge.restrict,h]
  · intro D ha e he
    have hn : e ≠ o.edge := fun h => rootEdge_notMem_internalEdges ha (h ▸ he)
    simp [RootEdge.restrict,hn]

end Witnesses

theorem SplitWitness.interface_mass (h : SplitWitness o S D) (hx : x ∈ subtourLP n) :
    1 - (cutSum x D - 2)/2 ≤ ∑ e ∈ interface D S, x e := by
  have hd : Disjoint (D \ S) (D ∩ S) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2
  have hm := cutSum_add_cutSum_of_disjoint x hd
  rw [sdiff_union_inter] at hm
  have ha := hx.2.2 _ h.first (fun he => h.avoid.1
    ((mem_sdiff.mp (he.symm ▸ mem_univ _ : o.u₀ ∈ D \ S)).1))
  have hb := hx.2.2 _ h.second (fun he => h.avoid.1
    ((mem_inter.mp (he.symm ▸ mem_univ _ : o.u₀ ∈ D ∩ S)).1))
  rw [interface, sum_betweenEdges x hd]
  linarith

/-- Not hitting a class containing the interface forces rank deficiency. -/
theorem SplitWitness.zero (h : SplitWitness o S D) (hx : x ∈ subtourLP n)
    (μ : TreeDist n (o.restrict x)) {F : Labels n} (hin : interface D S ⊆ F) :
    μ.probEvent (fun T => (F ∩ T).card = 0) ≤ (cutSum x D - 2)/2 := by
  classical
  refine le_trans ?_ (failure_of_excess hx μ h.nonempty h.avoid)
  rw [μ.probEvent_eq_sum, μ.probEvent_eq_sum]
  refine sum_le_sum fun T _ => ?_
  by_cases ht : μ.prob T = 0
  · simp [ht]
  by_cases hz : (F ∩ T).card = 0
  · have hfail : ¬ full D T := by
      intro hfull
      have hcross := (h.cross (μ.support_spanningTree T ht) hfull).trans
        (card_le_card (inter_subset_inter_right hin))
      omega
    simp [hz, hfail]
  · rw [ite_eq_right hz]
    by_cases hf : full D T <;> simp [hf, μ.prob_nonneg T]

/-- A first moment controls the upper tail after accounting for the zero event. -/
theorem double_le (hx : x ∈ subtourLP n) (μ : TreeDist n (o.restrict x))
    {F : Labels n} (hF : F ⊆ edgeFinset n) :
    μ.probEvent (fun T => 2 ≤ (F ∩ T).card) ≤
    (∑ e ∈ F, x e) - 1 + μ.probEvent (fun T => (F ∩ T).card = 0) := by
  classical
  have h := Charges.double_mass_from_mean univ μ.prob (fun T => (F ∩ T).card)
    (fun T _ => μ.prob_nonneg T)
  rw [μ.total] at h
  have he : μ.expectedCard F ≤ ∑ e ∈ F, x e := by
    rw [μ.expectedCard_eq_sum hF]
    refine sum_le_sum fun e _ => ?_
    by_cases h : e = o.edge
    · subst e; simpa [RootEdge.restrict] using hx.1 o.edge
    simp [RootEdge.restrict, h]
  rw [μ.probEvent_eq_sum, μ.probEvent_eq_sum]
  refine le_trans ?_ (add_le_add (sub_le_sub_right he 1) le_rfl)
  convert h using 1 <;> congr! 3

/-- The second interface limits the mass of the current class, giving
the two-or-more estimate in the reference-tree argument. -/
theorem paired_upper {D' : Finset (Fin n)} (h : SplitWitness o S D)
    (h' : SplitWitness o S D') (hx : x ∈ subtourLP n) (μ : TreeDist n (o.restrict x))
    {F : Labels n} (hin : interface D S ⊆ F) (hout : F ⊆ cutEdges S)
    (hd : Disjoint F (interface D' S)) :
    μ.probEvent (fun T => 2 ≤ (F ∩ T).card) ≤
    (cutSum x S - 2) + ((cutSum x D - 2)+(cutSum x D' - 2))/2 := by
  have hmass : (∑ e ∈ F, x e) + (∑ e ∈ interface D' S, x e) ≤ cutSum x S := by
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hout (interface_subset D' S))
      (fun e _ _ => hx.1 e)
  have hdbl := double_le hx μ (hout.trans (cutEdges_subset_edgeFinset'' S))
  linarith only [hmass, h'.interface_mass hx, hdbl, h.zero hx μ hin]

/-- The nearest class catches all zero events and the farthest class catches
all events of two or more. This works simultaneously for every subfamily. -/
theorem nested_tests (classes : Finset (Labels n)) (hne : classes.Nonempty)
    (chain : ∀ A ∈ classes, ∀ B ∈ classes, A ⊆ B ∨ B ⊆ A) :
    ∃ A ∈ classes, ∃ B ∈ classes, ∀ T : Labels n,
      (∃ F ∈ classes, (F ∩ T).card ≠ 1) ↔ (A ∩ T).card = 0 ∨ 2 ≤ (B ∩ T).card := by
  obtain ⟨A,hA,hmin⟩ := exists_min_image classes card hne
  obtain ⟨B,hB,hmax⟩ := exists_max_image classes card hne
  refine ⟨A,hA,B,hB,fun T => ?_⟩
  constructor
  · rintro ⟨F,hF,hcount⟩
    have ha : A ⊆ F := (chain A hA F hF).elim id (fun hs =>
      (eq_of_subset_of_card_le hs (hmin F hF)) ▸ Subset.refl _)
    have hb : F ⊆ B := (chain F hF B hB).elim id (fun hs =>
      (eq_of_subset_of_card_le hs (hmax F hF)) ▸ Subset.refl _)
    have hn : (A ∩ T).card ≤ (F ∩ T).card := card_le_card (inter_subset_inter_right ha)
    have hx : (F ∩ T).card ≤ (B ∩ T).card := card_le_card (inter_subset_inter_right hb)
    omega
  · rintro (h | h)
    · exact ⟨A,hA,by omega⟩
    · exact ⟨B,hB,by omega⟩


/-- The second root copy is attached by the free edge. Its remaining
incident coordinates are deleted. -/
def dropped (o : RootEdge n) : Labels n := (cutEdges {o.v₀}).erase o.edge

def referencePoint (o : RootEdge n) (x : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ dropped o then 0 else x e

theorem reference_marginal (hx : x ∈ subtourLP n) (o : RootEdge n) :
    ReferenceMarginal x (referencePoint o x) o := by
  constructor
  · intro e _
    unfold referencePoint
    split
    · exact hx.1 e
    exact le_rfl
  · intro D ha e he
    have hout : e ∉ dropped o := by
      intro hm
      exact ha.2 ((mem_internalEdges.mp he).2 _
        (mem_cutEdges_singleton.mp (mem_erase.mp hm).2).1)
    exact ite_eq_right hout

/-- This reference law exists without any entropy or conditioning argument.
Its marginals suffice for all reference-tree expectations. -/
theorem reference_exists (hn : 2 ≤ n) (hx : x ∈ subtourLP n) (ho : x o.edge = 1) :
    Nonempty (TreeDist n (referencePoint o x)) := by
  have hmem : o.edge ∈ cutEdges {o.v₀} := rootEdge_mem_cutEdges_singleton (Or.inr rfl)
  have hd : dropped o ⊆ edgeFinset n :=
    (erase_subset _ _).trans (cutEdges_subset_edgeFinset'' _)
  have hs : (∑ e ∈ dropped o, x e) = 1 := by
    have h := sum_erase_add _ x hmem
    rw [ho, ← cutSum, hx.2.1] at h
    unfold dropped
    linarith
  have htot : (∑ e ∈ edgeFinset n, referencePoint o x e) = (n : ℝ)-1 := by
    have h := sum_sdiff (f := x) hd
    rw [hs, sum_edgeFinset_eq hx] at h
    have heq : (∑ e ∈ edgeFinset n, referencePoint o x e) =
        ∑ e ∈ edgeFinset n \ dropped o, x e := by
      rw [← filter_notMem_eq_sdiff, sum_filter]
      exact sum_congr rfl fun e _ => by by_cases h' : e ∈ dropped o <;> simp [referencePoint,h']
    linarith
  refine exists_treeDist_of_inTreePolytope hn ⟨fun e _ => ite_nonneg le_rfl (hx.1 e), htot, ?_⟩
  intro S hS
  by_cases h : S = univ
  · subst S
    rw [insideEdges_univ, htot, card_univ, Fintype.card_fin]
  refine le_trans (b := ∑ e ∈ insideEdges S, x e) ?_ ?_
  · exact sum_le_sum fun e he => (reference_marginal hx o).dominated e (insideEdges_subset S he)
  rw [sum_insideEdges_eq hx]
  linarith [hx.2.2 S hS h]

/-- Every supported reference tree has the second root copy as a leaf,
attached through the free edge alone. -/
theorem free_leaf (ν : TreeDist n (referencePoint o x)) (hR : ν.prob R ≠ 0) :
    cutEdges {o.v₀} ∩ R = {o.edge} := by
  have ht := ν.support_spanningTree R hR
  have hsub : cutEdges {o.v₀} ∩ R ⊆ {o.edge} := by
    intro e he
    obtain ⟨hcut,her⟩ := mem_inter.mp he
    apply mem_singleton.mpr
    by_contra h
    have hd : e ∈ dropped o := mem_erase.mpr ⟨h,hcut⟩
    have hm := ν.marginals e (cutEdges_subset_edgeFinset'' _ hcut)
    rw [referencePoint, ite_eq_left hd] at hm
    have hle := single_le_sum (f := ν.prob) (fun T _ => ν.prob_nonneg T)
      (mem_filter.mpr ⟨mem_univ R,her⟩ : R ∈ univ.filter (fun T : Labels n => e ∈ T))
    exact hR (le_antisymm (hle.trans_eq hm) (ν.prob_nonneg R))
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_singleton]
  exact tree_cross ht (mem_singleton_self _) (show o.u₀ ∉ ({o.v₀} : Finset (Fin n)) by
    simpa using o.ne)

/-- A single reference distribution works for every valid witness system. -/
theorem exists_common_reference (hn : 2 ≤ n) (hx : x ∈ subtourLP n) (ho : x o.edge = 1) :
    ∃ ν : TreeDist n (referencePoint o x),
      (∀ R, ν.prob R ≠ 0 → cutEdges {o.v₀} ∩ R = {o.edge}) ∧
      (∀ S, ∀ w : Witnesses x o S, 0.968 ≤ ν.probEvent w.retain) := by
  obtain ⟨ν⟩ := reference_exists hn hx ho
  exact ⟨ν, fun _ => free_leaf ν, fun S w => w.retained_under hx ν (reference_marginal hx o)⟩

end RecursiveTSP.Retention
