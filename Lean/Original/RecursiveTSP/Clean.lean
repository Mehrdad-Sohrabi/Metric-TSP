import RecursiveTSP.Exclusions
import RecursiveTSP.Witness
import RecursiveTSP.Acceptance
import TSPGap.MaxFace
import TSPGap.TreeFace
import TSPGap.TreeDistBridge

/-!
# Internal ranks after an accepted exterior pair

A clean event requires several subsets of the accepted shore to achieve
their full internal tree rank. We bound the probability of each failure
directly from the conditional internal marginals. The same estimate proves
the tail bound (25), without conditioning again on the extremal shore.
-/
noncomputable section
namespace RecursiveTSP.Exterior.PairPlan
open Finset TSPGap Retention
variable {n : ℕ} {x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
  (P : PairPlan μ x) {A B U W : Finset (Fin n)} {F : Labels n}

/-- Restricting to a full-rank internal face is the same as conditioning
on connectivity for any statistic, before normalization. -/
theorem full_face_integral (μ : TreeDist n y) (hw : W.Nonempty) (f : Labels n → ℝ) :
    eventInt μ.prob (InducesTreeOn W) f =
      ∑ T, faceWeight μ.prob (indicatorCost (internalEdges W)) (W.card-1) T * f T := by
  classical
  refine sum_congr rfl fun T _ => ?_
  rw [faceWeight_indicatorCost_apply, inter_comm]
  by_cases hz : μ.prob T = 0
  · simp [hz]
  have hc := card_pos.mpr hw
  have hiff : InducesTreeOn W T ↔ (internalEdges W ∩ T).card = W.card - 1 := by
    rw [inducesTreeOn_iff_card (μ.support_spanningTree T hz)]
    omega
  simp [hiff,ite_mul]

/-- The event used for conditioning has probability at least that of
acceptance. This avoids a separate positivity hypothesis. -/
theorem connection_positive (hx : x ∈ subtourLP n) :
    0 < μ.probEvent (InducesTreeOn P.shore) := by
  classical
  have h : μ.expect (P.chance hx) ≤ μ.expect (fun T =>
      if InducesTreeOn P.shore T then (1:ℝ) else 0) := by
    refine avg_mono μ fun T hT => ?_
    by_cases ht : P.chance hx T = 0
    · rw [ht]
      split <;> norm_num
    obtain ⟨i,j,hij⟩ := P.supported hx ht
    rw [ite_eq_left (show InducesTreeOn P.shore T from ⟨μ.support_spanningTree T hT,hij.1⟩)]
    exact (P.chance_bounds hx T).2
  rw [P.chance_mean hx, μ.expect_indicator, one_mul] at h
  exact lt_of_lt_of_le (by norm_num) h

private theorem inside_count (hf : F ⊆ internalEdges W) :
    InsideFunctionDetermined W (fun T => ((T ∩ F).card : ℝ)) := by
  intro T T' h
  have aux (R : Labels n) : R ∩ F = insidePart W R ∩ F := by
    ext e
    rw [mem_inter, mem_inter, mem_insidePart]
    exact ⟨fun he => ⟨⟨he.1, (mem_internalEdges.mp (hf he.2)).2⟩, he.2⟩,
      fun he => ⟨he.1.1,he.2⟩⟩
  dsimp only
  rw [aux T,aux T',h]

/-- The mean of every internal count weakly increases on acceptance. -/
theorem internal_count_lower (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    (hw : P.shore.Nonempty) (hF : F ⊆ internalEdges P.shore) :
    0.115 * expCard μ.prob F ≤
      μ.expect (fun T => ((T ∩ F).card : ℝ) * P.chance hx T) := by
  have htop : ∀ T, μ.prob T ≠ 0 → (T ∩ internalEdges P.shore).card ≤ P.shore.card-1 := by
    intro T hT
    rw [inter_comm]
    have := card_internal_inter_add_one_le (μ.support_spanningTree T hT) hw
    omega
  have hfix : FixedRankWeight (n-1) μ.prob := fun T hT => (μ.support_spanningTree T hT).2.1
  have hl := expCard_face_inside_lower hμ.treeRealStable hfix
    μ.prob_nonneg μ.total htop hF
  have hm : μ.probEvent (InducesTreeOn P.shore) =
      totalMass (faceWeight μ.prob (indicatorCost (internalEdges P.shore)) (P.shore.card-1)) := by
    rw [probEvent_eq_eventMass, ← eventInt_one, full_face_integral μ hw]
    simp only [mul_one,totalMass]
  apply le_of_mul_le_mul_right _ (P.connection_positive hx)
  rw [P.accepted_interior hx hμ (inside_count hF), full_face_integral μ hw, hm]
  rw [mul_assoc, mul_comm _ (0.115:ℝ)]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

/-- Joint weight of acceptance and a failure of internal rank on U. -/
def failed (hx : x ∈ subtourLP n) (U : Finset (Fin n)) (T : Labels n) : ℝ :=
  if (T ∩ internalEdges U).card + 1 = U.card then 0 else P.chance hx T

theorem failed_nonneg (hx : x ∈ subtourLP n) (U : Finset (Fin n)) (T : Labels n) :
    0 ≤ P.failed hx U T := ite_nonneg le_rfl (P.chance_bounds hx _).1

/-- Given acceptance, any nonempty internal set U fails its rank test
with probability at most half its cut excess. -/
theorem failed_le (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    (hmatch : ∀ e ∈ internalEdges P.shore, y e = x e)
    (hu : U.Nonempty) (hs : U ⊆ P.shore) :
    μ.expect (P.failed hx U) ≤ 0.115 * ((cutSum x U - 2)/2) := by
  have hl := P.internal_count_lower hx hμ (hu.mono hs) (internalEdges_mono hs)
  rw [expCard_prob_internalEdges, sum_congr rfl (fun e he => hmatch e (internalEdges_mono hs he)),
    sum_internalEdges_eq hx] at hl
  have hr : μ.expect (fun T => P.failed hx U T +
      ((T ∩ internalEdges U).card : ℝ) * P.chance hx T) ≤
      μ.expect (fun T => ((U.card : ℝ)-1) * P.chance hx T) := by
    refine avg_mono μ fun T hT => ?_
    have ht := card_internal_inter_add_one_le (μ.support_spanningTree T hT) hu
    rw [inter_comm] at ht
    have hp := (P.chance_bounds hx T).1
    unfold failed
    split
    · rw [zero_add]
      apply mul_le_mul_of_nonneg_right _ hp
      exact le_sub_iff_add_le.mpr (by exact_mod_cast ht)
    · rename_i hn
      have hh : ((T ∩ internalEdges U).card : ℝ) + 1 + 1 ≤ U.card := by
        exact_mod_cast (show (T ∩ internalEdges U).card + 1 + 1 ≤ U.card by omega)
      linarith [mul_le_mul_of_nonneg_right hh hp]
  rw [μ.expect_add, μ.expect_mul_left, P.chance_mean hx] at hr
  linarith only [hl,hr]

/-- Stronger form of (25). Two or more labels crossing a split of U require
at least one of the two parts to fail its rank test. This does not require
the separate cleanliness tests on U or on its companion. -/
theorem accepted_crossing_tail (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    (hmatch : ∀ e ∈ internalEdges P.shore, y e = x e)
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) (hs : A ∪ B ⊆ P.shore) :
    μ.expect (fun T => if 2 ≤ (betweenEdges A B ∩ T).card then P.chance hx T else 0) ≤
      0.115 * ((∑ e ∈ betweenEdges A B, x e) - 1 + (cutSum x (A ∪ B) - 2)/2) := by
  have hA := P.failed_le hx hμ hmatch ha (subset_union_left.trans hs)
  have hB := P.failed_le hx hμ hmatch hb (subset_union_right.trans hs)
  have h : μ.expect (fun T => if 2 ≤ (betweenEdges A B ∩ T).card then P.chance hx T else 0) ≤
      μ.expect (fun T => P.failed hx A T + P.failed hx B T) := by
    refine avg_mono μ fun T hT => ?_
    by_cases ht : 2 ≤ (betweenEdges A B ∩ T).card
    · rw [ite_eq_left ht]
      have hcount := card_internal_union_inter hd T
      have hbound := card_internal_inter_add_one_le (μ.support_spanningTree T hT)
        (ha.mono (subset_union_left (s₂ := B)))
      rw [card_union_of_disjoint hd] at hbound
      have hn := (P.chance_bounds hx T).1
      unfold failed
      rw [inter_comm T (internalEdges A), inter_comm T (internalEdges B)]
      split <;> split
      · omega
      all_goals linarith
    · rw [ite_eq_right ht]
      exact add_nonneg (P.failed_nonneg hx A T) (P.failed_nonneg hx B T)
  rw [μ.expect_add] at h
  rw [sum_betweenEdges x hd]
  linarith only [h,hA,hB,cutSum_add_cutSum_of_disjoint x hd]


variable {V : Finset (Fin n)} {r : Fin n}

open Geometry

/-- All three rank tests. If neither extremal shore is small, the last
test is automatic on acceptance, since U ∪ V = A ∪ B. -/
def Clean (A B U V : Finset (Fin n)) (T : Labels n) : Prop :=
  full U T ∧ full V T ∧ full (A ∪ B) T

open Classical in
/-- Conditional weight of discounts rejected as unclean. -/
def dirty (hx : x ∈ subtourLP n) (A B U V : Finset (Fin n)) (T : Labels n) : ℝ :=
  if Clean A B U V T then 0 else P.chance hx T

theorem dirty_bounds (hx : x ∈ subtourLP n) (A B U V : Finset (Fin n)) (T : Labels n) :
    0 ≤ P.dirty hx A B U V T ∧ P.dirty hx A B U V T ≤ P.chance hx T := by
  unfold dirty
  split
  · exact ⟨le_rfl,(P.chance_bounds hx T).1⟩
  exact ⟨(P.chance_bounds hx T).1,le_rfl⟩

private theorem all_tests (hx : x ∈ subtourLP n) (A B U V : Finset (Fin n)) (T : Labels n) :
    P.dirty hx A B U V T ≤ P.failed hx U T + P.failed hx V T + P.failed hx (A ∪ B) T := by
  classical
  have h := (P.chance_bounds hx T).1
  have hf (D : Finset (Fin n)) : P.failed hx D T =
      (if full D T then 0 else P.chance hx T) := by
    by_cases ht : full D T <;> simp [failed, full, inter_comm T] at ht ⊢ <;> simp [ht]
  rw [hf,hf,hf]
  by_cases hu : full U T <;> by_cases hv : full V T <;> by_cases hab : full (A ∪ B) T <;>
    simp [dirty,Clean,hu,hv,hab] <;> linarith

theorem failure_budget (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    (hmatch : ∀ e ∈ internalEdges P.shore, y e = x e)
    (h : Marked x r A B) (hu : Extremal x r A B U) (hv : Extremal x r B A V)
    (hw : P.shore = U ∪ V) :
    μ.expect (P.dirty hx A B U V) ≤ 0.115 * (0.017+0.003+0.00025)/2 := by
  have h₁ := P.failed_le hx hμ hmatch (h.left.mono hu.inside)
    (show U ⊆ P.shore by rw [hw]; exact subset_union_left)
  have h₂ := P.failed_le hx hμ hmatch (h.right.mono hv.inside)
    (show V ⊆ P.shore by rw [hw]; exact subset_union_right)
  have hpre := avg_mono μ (fun T _ => P.all_tests hx A B U V T)
  rw [μ.expect_add,μ.expect_add] at hpre
  have h₃ := P.failed_le hx hμ hmatch (h.left.mono (subset_union_left (s₂ := B)))
    (show A ∪ B ⊆ P.shore by rw [hw]; exact union_subset_union hu.inside hv.inside)
  by_cases hs : cutSum x U ≤ 2.00025 ∨ cutSum x V ≤ 2.00025
  · rcases hs with hs | hs
    · linarith only [h₁,h₂,h₃,hpre,hs,hv.bound h.flip,h.joint]
    · linarith only [h₁,h₂,h₃,hpre,hs,hu.bound h,h.joint]
  have heq : P.shore = A ∪ B := by
    rw [hw, hu.same_or_small.resolve_right (fun h => hs (Or.inl h)),
      hv.same_or_small.resolve_right (fun h => hs (Or.inr h))]
  have hzero : μ.expect (P.failed hx (A ∪ B)) ≤ μ.expect (fun _ => 0) := by
    refine avg_mono μ fun T hT => ?_
    by_cases ht : P.chance hx T = 0
    · simp [failed,ht]
    obtain ⟨i,j,hij⟩ := P.supported hx ht
    have hc := (inducesTreeOn_iff_card (μ.support_spanningTree T hT) P.shore).mp
      ⟨μ.support_spanningTree T hT,hij.1⟩
    rw [heq,inter_comm] at hc
    exact le_of_eq (ite_eq_left hc)
  rw [μ.expect_const] at hzero
  linarith only [h₁,h₂,hzero,hpre,hu.bound h,hv.bound h.flip]

private theorem decompose_side (hd : Disjoint U V) :
    cutEdges U = betweenEdges U V ∪ side U V ∧ Disjoint (betweenEdges U V) (side U V) := by
  have hs : ∀ u ∈ U, u ∉ V := fun _ h => disjoint_left.mp hd h
  constructor
  · ext e
    induction e using Sym2.ind with
    | _ u v =>
      have hu := hs u
      have hv := hs v
      simp only [mem_cutEdges_pair, mem_union, side, mem_betweenEdges_pair, mem_compl]
      tauto
  · refine disjoint_left.mpr fun e h1 h2 => ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [side, mem_betweenEdges_pair, mem_compl,mem_union] at h1 h2
      tauto

private theorem one_side_count (hd : Disjoint U V) {T : Labels n}
    {i j : Sym2 (Fin n)} (hi : i ∈ side U V) (hj : j ∈ side V U)
    (hpair : T ∩ cutEdges (U ∪ V) = {i,j})
    (hu : full U T) (hv : full V T) (hw : full (U ∪ V) T) :
    (cutEdges U ∩ T).card = 2 := by
  have hc : (side U V ∩ T) = {i} := by
    ext e
    rw [mem_inter,mem_singleton]
    constructor
    · intro h
      have he : e ∈ ({i,j} : Labels n) := by
        rw [← hpair, ← side_partition]
        exact mem_inter.mpr ⟨h.2,mem_union_left _ h.1⟩
      rcases mem_insert.mp he with he | he
      · exact he
      exact (disjoint_left.mp (side_disjoint hd) h.1 ((mem_singleton.mp he).symm ▸ hj)).elim
    · intro he
      subst e
      exact ⟨hi,(mem_inter.mp (hpair.symm ▸ mem_insert_self i {j} :
        i ∈ T ∩ cutEdges (U ∪ V))).1⟩
  have hdisj : Disjoint (betweenEdges U V ∩ T) (side U V ∩ T) :=
    Disjoint.mono inter_subset_left inter_subset_left (decompose_side hd).2
  rw [(decompose_side hd).1, union_inter_distrib_right,card_union_of_disjoint hdisj,
    hc, card_singleton, card_between_eq_one_of_counts hd hu hv hw]

/-- On clean accepted outcomes the two extremal shores are both even. -/
theorem clean_even (hx : x ∈ subtourLP n) {T : Labels n} (hT : μ.prob T ≠ 0)
    (ha : P.chance hx T ≠ 0) (hd : Disjoint U V) (hw : P.shore = U ∪ V)
    (hl : P.left ⊆ side U V) (hr : P.right ⊆ side V U) (hc : Clean A B U V T) :
    (cutEdges U ∩ T).card = 2 ∧ (cutEdges V ∩ T).card = 2 := by
  obtain ⟨i,j,hij⟩ := P.supported hx ha
  have hfull := (inducesTreeOn_iff_card (μ.support_spanningTree T hT) P.shore).mp
    ⟨μ.support_spanningTree T hT,hij.1⟩
  have hpair := hij.2
  rw [hw] at hfull hpair
  refine ⟨one_side_count hd (hl i.property) (hr j.property) hpair hc.1 hc.2.1 hfull,
    one_side_count hd.symm (hr j.property) (hl i.property) ?_ hc.2.1 hc.1 ?_⟩
  · rw [union_comm, hpair, pair_comm]
  · rw [union_comm]; exact hfull

end RecursiveTSP.Exterior.PairPlan
