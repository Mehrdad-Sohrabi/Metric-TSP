import RecursiveTSP.Projection
import RecursiveTSP.Exclusions
import TSPGap.TreeDistBridge
import TSPGap.TreeFace
import TSPGap.MaxFace
import TSPGap.Lemma57

/-!
# Boundary conditioning and the exterior-pair construction

We first condition on internal connectivity and then delete the forbidden
and complementary boundary labels. The rank and stability inequalities
give the bounds on both surviving sides and on their total mean. The
spectral representation of this final conditional law is an input.
-/

noncomputable section
namespace RecursiveTSP
open Finset TSPGap

variable {n : ℕ} {x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
  {r : Fin n} {W : Finset (Fin n)} {L R D : Labels n}
  {h : Geometry.ExteriorData x r W L R D}

def Geometry.ExteriorData.test (h : Geometry.ExteriorData x r W L R D) :
    Exterior.PairTest n where
  shore := W
  left := L \ D
  right := R \ D
  sep := h.disjoint.mono sdiff_subset sdiff_subset
  subset := (union_subset_union sdiff_subset sdiff_subset).trans h.partition.subset

namespace Exterior

def connMass (μ : TreeDist n y) (W : Finset (Fin n)) : ℝ :=
  totalMass (faceWeight μ.prob (indicatorCost (internalEdges W)) (W.card-1))

def connLaw (μ : TreeDist n y) (W : Finset (Fin n)) :=
  faceDist μ.prob (indicatorCost (internalEdges W)) (W.card-1)

/-- Maps a subset of the allowed label type back to the full ground set. -/
def original {L : Labels n} (S : Finset ↥L) : Labels n :=
  S.map (Function.Embedding.subtype _)

theorem original_sub {L : Labels n} (S : Finset ↥L) : original S ⊆ L := by
  intro i hi
  obtain ⟨i,_,rfl⟩ := mem_map.mp hi
  exact i.property

/-- The labels discarded after the first conditioning. -/
def omitLabels (W : Finset (Fin n)) {L R : Labels n} (S : Finset ↥L) (T : Finset ↥R) :=
  cutEdges W \ (original S ∪ original T)

/-- Inputs for the connectivity conditioning. -/
structure Matched (μ : TreeDist n y) (h : Geometry.ExteriorData x r W L R D) : Prop where
  entropy : IsMaxEntropyLimit μ
  inside : ∀ e ∈ internalEdges W, y e = x e
  boundary : ∀ e ∈ cutEdges W, y e = x e

namespace Matched
variable (M : Matched μ h)

private theorem rank (μ : TreeDist n y) : FixedRankWeight (n-1) μ.prob :=
  fun T hT => (μ.support_spanningTree T hT).2.1

private theorem ceiling (μ : TreeDist n y) (h : Geometry.ExteriorData x r W L R D) : ∀ T, μ.prob T ≠ 0 → (T ∩ internalEdges W).card ≤ W.card - 1 := by
  intro T hT
  rw [inter_comm]
  have hcard := card_internal_inter_add_one_le (μ.support_spanningTree T hT) h.nonempty
  omega

include M in
theorem deficit (hx : x ∈ subtourLP n) :
    faceDeficiency μ.prob (internalEdges W) (W.card-1) = cutSum x W / 2 - 1 := by
  have hn : 1 ≤ W.card := card_pos.mpr h.nonempty
  rw [faceDeficiency, Nat.cast_sub hn, Nat.cast_one, expCard_prob_internalEdges,
    sum_congr rfl M.inside, sum_internalEdges_eq hx]
  ring

include M in
theorem connected (hx : x ∈ subtourLP n) : 0.99 ≤ connMass μ W := by
  have hp := one_sub_faceDeficiency_le_faceMass μ.prob_nonneg μ.total (ceiling μ h)
  rw [M.deficit hx] at hp
  unfold connMass
  linarith only [hp, h.cut]

include M in
theorem positive (hx : x ∈ subtourLP n) : 0 < connMass μ W :=
  lt_of_lt_of_le (by norm_num) (M.connected hx)

include M in
theorem stable (hx : x ∈ subtourLP n) : IsRealStable (genPoly (connLaw μ W)) :=
  isRealStable_genPoly_maxFaceDist M.entropy.treeRealStable (rank μ) μ.prob_nonneg
    (ceiling μ h) (M.positive hx)

include M in
theorem normalized (hx : x ∈ subtourLP n) : FixedRankNormalized (n-1) (connLaw μ W) :=
  fixedRankNormalized_faceDist (rank μ) μ.prob_nonneg (M.positive hx)

private theorem external {F : Labels n} (hs : F ⊆ cutEdges W) : F ⊆ (internalEdges W)ᶜ := by
  intro e he
  obtain ⟨a,_,b,hb,rfl⟩ := (mem_filter.mp (hs he)).2
  exact mem_compl.mpr fun h' =>
    mem_compl.mp hb ((mem_internalEdges.mp h').2 b (by simp))

include M in
theorem expected_le (hx : x ∈ subtourLP n) {F : Labels n} (hF : F ⊆ cutEdges W) :
    expCard (connLaw μ W) F ≤ ∑ e ∈ F, x e := by
  have hu := expCard_face_outside_upper M.entropy.treeRealStable (rank μ)
    μ.prob_nonneg μ.total (ceiling μ h) (external hF)
  rw [expCard_prob_eq_sum μ (hF.trans (cutEdges_subset_edgeFinset W)),
    sum_congr rfl (fun e he => M.boundary e (hF he))] at hu
  rw [connLaw, expCard_faceDist]
  exact (div_le_iff₀ (M.positive hx)).mpr hu

include M in
theorem total_lower (hx : x ∈ subtourLP n) :
    2 ≤ expCard (connLaw μ W) (cutEdges W) := by
  have hl := expCard_face_outside_lower M.entropy.treeRealStable (rank μ)
    μ.prob_nonneg μ.total (ceiling μ h) (external (Subset.rfl : cutEdges W ⊆ cutEdges W))
  rw [M.deficit hx, expCard_prob_eq_sum μ (cutEdges_subset_edgeFinset W),
    sum_congr rfl M.boundary] at hl
  rw [connLaw, expCard_faceDist]
  refine (le_div_iff₀ (M.positive hx)).mpr (le_trans ?_ hl)
  apply mul_le_mul_of_nonneg_right _ (M.positive hx).le
  have h₂ := hx.2.2 W h.nonempty (fun he => h.root (he.symm ▸ mem_univ r))
  change 2 ≤ cutSum x W - _
  linarith

include M in
private theorem loss (hx : x ∈ subtourLP n) {F : Labels n} (hF : F ⊆ cutEdges W)
    (S : Finset ↥(F \ D)) :
    expCard (connLaw μ W) F - expCard (connLaw μ W) (original S) ≤
      (∑ e ∈ D ∩ F, x e) + ∑ i ∈ Sᶜ, x i.val := by
  have hsub : original S ⊆ F := (original_sub S).trans sdiff_subset
  rw [← expCard_sdiff_of_subset _ hsub]
  refine le_trans (M.expected_le hx (sdiff_subset.trans hF)) ?_
  have h₁ : (∑ i ∈ S, x i.val) + (∑ i ∈ Sᶜ, x i.val) =
      ∑ e ∈ F \ D, x e :=
    (sum_add_sum_compl S (fun i => x i.val)).trans
      (sum_subtype (F \ D) (fun i => Iff.rfl) x).symm
  have h₂ : (∑ e ∈ original S, x e) = ∑ i ∈ S, x i.val :=
    sum_subtype_map_embedding (fun _ _ => rfl)
  have h₃ := sum_sdiff (f := x) (inter_subset_right : D ∩ F ⊆ F)
  rw [show F \ (D ∩ F) = F \ D by ext e; simp] at h₃
  linarith only [sum_sdiff (f := x) hsub, h₁, h₂, h₃]

/-- Scalar slack in the bipartite flow cut. -/
def demand (x : Sym2 (Fin n) → ℝ) {L R : Labels n} (S : Finset ↥L) (T : Finset ↥R) : ℝ :=
  1-outside (fun i => x i.val) (fun j => x j.val) S T-0.02075

include M in
/-- Bounds after conditioning on connectivity but before deleting the
complementary labels, in terms of the actual conditional marginal sums. -/
theorem before_delete (hx : x ∈ subtourLP n) (S : Finset ↥(L \ D)) (T : Finset ↥(R \ D)) :
    let m := connLaw μ W
    let t := expCard m (cutEdges W)
    let d := demand x S T
    d + (t-2) ≤ expCard m (original S) ∧
    d + (t-2) ≤ expCard m (original T) ∧
    expCard m (omitLabels W S T) ≤ 1-d := by
  have hL : L ⊆ cutEdges W := subset_union_left.trans h.partition.subset
  have hR : R ⊆ cutEdges W := subset_union_right.trans h.partition.subset
  have hl := M.loss hx hL S
  have hr := M.loss hx hR T
  have hl' := (M.expected_le hx hL).trans h.left
  have hr' := (M.expected_le hx hR).trans h.right
  have ht := expCard_union_of_disjoint (connLaw μ W) h.disjoint
  rw [h.partition] at ht
  have hs : original S ⊆ L := (original_sub S).trans sdiff_subset
  have ht' : original T ⊆ R := (original_sub T).trans sdiff_subset
  have hb : (∑ e ∈ D ∩ L, x e) + (∑ e ∈ D ∩ R, x e) ≤ 0.02075 := by
    rw [← sum_union (h.disjoint.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, h.partition, inter_eq_left.mpr h.subset]
    exact h.total
  dsimp only [demand, outside, omitLabels]
  rw [expCard_sdiff_of_subset _ ((union_subset_union hs ht').trans h.partition.subset),
    expCard_union_of_disjoint _ (h.disjoint.mono hs ht')]
  exact ⟨by linarith only [hl,h.ban₁,ht,hr',sum_nonneg (s := Tᶜ) (fun i _ => hx.1 i.val)],
    by linarith only [hr,h.ban₂,ht,hl',sum_nonneg (s := Sᶜ) (fun i _ => hx.1 i.val)],
    by linarith only [hl,hr,hb,ht]⟩

end Matched

/-- Data of the projection process on the surviving labels. Both the
means and the two-row minor expansion refer to the actual law after the
two successive conditions. -/
structure ProjectedLaw (μ : TreeDist n y) (h : Geometry.ExteriorData x r W L R D)
    (S : Finset ↥(L \ D)) (T : Finset ↥(R \ D)) where
  k : ℕ
  p : Fin k → ℝ
  u : ↥(L \ D) → ℝ
  v : ↥(R \ D) → ℝ
  U : Fin k → ↥(L \ D) → ℝ
  V : Fin k → ↥(R \ D) → ℝ
  eig : ∀ l, 0 ≤ p l ∧ p l ≤ 1
  unit : energy S u + energy T v = 1
  units : ∀ l, energy S (U l) + energy T (V l) = 1
  orthog : ∀ l, (∑ i ∈ S, u i * U l i) + (∑ j ∈ T, v j * V l j) = 0
  left : energy S u+(∑ l, p l * energy S (U l)) =
    expCard (avoidDist (connLaw μ W) (omitLabels W S T)) (original S)
  right : energy T v+(∑ l, p l * energy T (V l)) =
    expCard (avoidDist (connLaw μ W) (omitLabels W S T)) (original T)
  minors : (∑ i ∈ S, ∑ j ∈ T, h.test.cell μ i j) =
    connMass μ W * totalMass (avoidWeight (connLaw μ W) (omitLabels W S T)) *
      (∑ l, p l * zeroHits (univ.erase l) p *
        (∑ i ∈ S, ∑ j ∈ T, (u i * V l j - v j * U l i)^2))

/-- The remaining probabilistic input is the projection representation
on each rectangle of positive demand. -/
structure BoundaryLaw (μ : TreeDist n y) (h : Geometry.ExteriorData x r W L R D)
    extends Matched μ h where
  representation : ∀ (S : Finset ↥(L \ D)) (T : Finset ↥(R \ D)),
    0 < target (Matched.demand x S T) → Nonempty (ProjectedLaw μ h S T)

namespace BoundaryLaw
variable (K : BoundaryLaw μ h)

include K in
theorem projection (hx : x ∈ subtourLP n) (S : Finset ↥(L \ D)) (T : Finset ↥(R \ D))
    (ht : 0 < target (Matched.demand x S T)) :
    Nonempty (Projection S T (Matched.demand x S T) (∑ i ∈ S, ∑ j ∈ T, h.test.cell μ i j)) := by
  let m := connLaw μ W
  let F := original S ∪ original T
  let C := omitLabels W S T
  let q := avoidDist m C
  let t := expCard m (cutEdges W)
  let d := Matched.demand x S T
  have hd : 0 < d := by change 0 < target d at ht; unfold target at ht; linarith
  obtain ⟨M⟩ := K.representation S T ht
  have hn := K.toMatched.normalized hx
  have hnn : WeightNonneg m := hn.nonneg
  have htot : totalMass m = 1 := hn.total
  have hrank : FixedRankWeight (n-1) m :=
    fun J hJ => Classical.byContradiction fun he => hJ (hn.supported J he)
  have hstable : IsRealStable (genPoly m) := K.toMatched.stable hx
  have hb := K.toMatched.before_delete hx S T
  change d + (t-2) ≤ expCard m (original S) ∧ d + (t-2) ≤ expCard m (original T) ∧
    expCard m C ≤ 1-d at hb
  have hmiss : d ≤ totalMass (avoidWeight m C) := by
    rw [totalMass_avoidWeight]
    refine le_trans ?_ (le_weightMass_avoid hnn C)
    linarith only [htot,hb.2.2]
  have hm := hd.trans_le hmiss
  have hsub : F ⊆ cutEdges W := (union_subset_union
    ((original_sub S).trans sdiff_subset) ((original_sub T).trans sdiff_subset)).trans
      h.partition.subset
  have hsep : Disjoint (original S) (original T) :=
    h.disjoint.mono ((original_sub S).trans sdiff_subset) ((original_sub T).trans sdiff_subset)
  have hFC : Disjoint F C := disjoint_left.mpr fun _ he hc => (mem_sdiff.mp hc).2 he
  have hlow (A : Labels n) (ha : A ⊆ F) : expCard m A ≤ expCard q A := by
    have he := expCard_avoid_ge hstable hrank hnn (hFC.mono_left ha)
    rw [htot,mul_one] at he
    apply le_of_mul_le_mul_right _ hm
    rw [expCard_avoidDist_mul m C A hm]
    exact he
  have he : expCard m C = t-expCard m F := expCard_sdiff_of_subset m hsub
  have hhigh : expCard q F ≤ t := by
    have hi := expCard_avoid_le hstable hrank hnn hFC
    rw [htot,mul_one,he, add_sub_cancel] at hi
    apply le_of_mul_le_mul_right _ hm
    rw [expCard_avoidDist_mul m C F hm]
    exact hi
  have hsum : 1+(∑ l, M.p l) = expCard q F := by
    rw [expCard_union_of_disjoint q hsep, ← M.left, ← M.right]
    have hprod : (∑ l, M.p l * energy S (M.U l)) + (∑ l, M.p l * energy T (M.V l)) =
        ∑ l, M.p l := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun l _ => by rw [← mul_add,M.units l,mul_one]
    linarith only [M.unit,hprod]
  have he₀ : 2 ≤ t := K.toMatched.total_lower hx
  have he₁ : t ≤ 2.02 :=
    (K.toMatched.expected_le hx (Subset.rfl : cutEdges W ⊆ cutEdges W)).trans h.cut
  exact ⟨⟨M.k,M.p,M.u,M.v,M.U,M.V,t-2,connMass μ W,totalMass (avoidWeight m C),
    ⟨by linarith only [he₀],by linarith only [he₁]⟩,K.toMatched.connected hx,hmiss,
    M.eig,M.unit,M.units,M.orthog,
    M.left.symm ▸ (hb.1.trans (hlow _ subset_union_left)),
    M.right.symm ▸ (hb.2.1.trans (hlow _ subset_union_right)),
    by linarith only [he,hsum,hb.2.2,hlow F (Subset.rfl)],by linarith only [hsum,hhigh],
    M.minors⟩⟩

def plan (K : BoundaryLaw μ h) (hx : x ∈ subtourLP n) : PairPlan μ x :=
  h.test.ofProjections (fun S T ht => K.projection hx S T ht)

end BoundaryLaw
end Exterior
end RecursiveTSP
