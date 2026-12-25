import Reservations.FullIncoming

/-!
# The remaining wall tests for a fractional comparison

Restoration stops at equality. One vector covers the portion lost to
reclassification, up to the missing demand after the other purchases.
The supplementary vector pays any initial deficit still required.
Only a wall with a larger cut can incur positive initial deficit.
-/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
  {F : Offer n I P C} {H : Cells (Cities n) V}
  (D : Diagram F H) {x c : Edge n → ℝ} {s : I → ℝ} {z : ℝ}
  [Fintype P] [Fintype I] [DecidableEq I] [Fintype C] (A : PrimaryFlow F x c s)
  [∀ q, DecidableEq (V q)] (S : ∀ q, Finset (Test (V q)))

def shortfall (x : Edge n → ℝ) (r : Fin n) (z : ℝ) (H : Cells (Cities n) V)
    {q : P} (X : Test (V q)) :=
  max 0 (1 - incoming x r (factor z) (H.expand X.inside) (H.expand X.outside))

def removed (A : PrimaryFlow F x c s) (H : Cells (Cities n) V)
    {q : P} (X : Test (V q)) :=
  lost A.a (F.owned q) (H.expand X.inside) (H.expand X.outside)

omit [Fintype I] [DecidableEq I] [Fintype C] [∀ q, DecidableEq (V q)] in
include D in
theorem ordinary (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (r : Fin n) {q : P} (X : Test (V q)) (ok : X.Valid (D.adj q))
    (small : cutSum (splitPoint x r) (H.expand X.outside \ H.expand X.inside) ≤
      2 + Retention.eta z) : shortfall x r z H X = 0 := by
  have proper : Fin.last n ∉ H.expand X.outside :=
    fun h => (D.exterior _).mpr rfl ((H.order _ _).mpr (D.below q) (H.expand_sub h))
  have sub := H.expands ok.1.sub
  obtain ⟨u,hu⟩ := ok.1.nonempty
  obtain ⟨w,hw⟩ := H.point (H.child q u)
  have ne : (H.expand X.inside).Nonempty := ⟨w,mem_biUnion.mpr ⟨u,hu,hw⟩⟩
  have un := union_sdiff_of_subset sub
  have h := Completion.ordinary_wall (split_feasible hx r) disjoint_sdiff_self_right ne
    (by rw [un]; exact fun e => proper (e ▸ mem_univ _))
    (by rw [Retention.threshold]; linarith [hz.2]) small
  rw [un] at h
  unfold shortfall
  rw [incoming_eq x r _ (fun h => proper (sub h))]
  exact max_eq_left (sub_nonpos.mpr h)

omit [Fintype P] [Fintype I] in
theorem nonneg_row (F : Offer n I P C) (H : Cells (Cities n) V)
    {w : C → ℝ} (hw : 0 ≤ w) (i : Rows S ⊕ Dir I) :
    0 ≤ (incidence S (F.arcs H) F.target *ᵥ w) i := by
  refine sum_nonneg fun j _ => mul_nonneg ?_ (hw j)
  rcases Multi.binary (S := S) (arcs := F.arcs H) (target := F.target) i j with h|h <;> simp [h]

structure Restore (A : PrimaryFlow F x c s) (H : Cells (Cities n) V)
    (S : ∀ q, Finset (Test (V q))) (z : ℝ) (y : Rows S ⊕ Dir I → ℝ) where
  restore : C → ℝ
  special : C → ℝ
  nn : 0 ≤ restore
  nn' : 0 ≤ special
  reclassified : ∀ q (X : ↥(S q)), 0 < y (.inl ⟨q,X⟩) → X.val.wallSize = 1 →
    min (A.removed H X.val)
      (1 - (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inl ⟨q,X⟩)
         - (incidence S (F.arcs H) F.target *ᵥ special) (.inl ⟨q,X⟩)) ≤ (incidence S (F.arcs H) F.target *ᵥ restore) (.inl ⟨q,X⟩)
  deficient : ∀ q (X : ↥(S q)), 0 < y (.inl ⟨q,X⟩) → X.val.wallSize = 1 →
    2 + Retention.eta z < cutSum (splitPoint x F.root) (H.expand X.val.outside \ H.expand X.val.inside) →
    min (shortfall x F.root z H X.val)
      (1 - (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inl ⟨q,X⟩)
         - (incidence S (F.arcs H) F.target *ᵥ restore) (.inl ⟨q,X⟩)) ≤
      (incidence S (F.arcs H) F.target *ᵥ special) (.inl ⟨q,X⟩)

variable {S} {A} {y : Rows S ⊕ Dir I → ℝ}

def Restore.vector (B : A.Restore H S z y) := A.start z + B.restore + B.special

omit [Fintype P] in
theorem Restore.nn_vector (B : A.Restore H S z y) (hx : x ∈ subtourLP n)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ B.vector :=
  add_nonneg (add_nonneg (A.nonnegative hx hz) B.nn) B.nn'

theorem Restore.sufficient (B : A.Restore H S z y) (hx : x ∈ subtourLP n)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (i : Rows S ⊕ Dir I) (hi : 0 < y i) :
    demand S i ≤ (incidence S (F.arcs H) F.target *ᵥ B.vector) i := by
  have h := nonneg_row S F H B.nn i
  have h' := nonneg_row S F H B.nn' i
  rw [vector,mulVec_add,mulVec_add,Pi.add_apply,Pi.add_apply]
  rcases i with ⟨q,X⟩|d
  · have valid := (ok q _).mp X.property
    change X.val.demand ≤ _
    have hw := valid.2
    by_cases zero : X.val.wallSize = 0
    · rw [Test.demand,zero,Nat.cast_zero,sub_zero]
      exact le_trans (preserved D A S hx hz q X valid zero)
        ((le_add_of_nonneg_right h).trans (le_add_of_nonneg_right h'))
    have one : X.val.wallSize = 1 := by omega
    rw [Test.demand,one,Nat.cast_one,show (2:ℝ)-1 = 1 by norm_num]
    by_contra! bad
    rcases min_le_iff.mp (B.reclassified q X hi one) with full|enough
    case inr => linarith only [enough,bad]
    have first := (A.comparison H S hx hz q X).trans (add_le_add le_rfl full)
    have last : shortfall x F.root z H X.val ≤
        (incidence S (F.arcs H) F.target *ᵥ B.special) (.inl ⟨q,X⟩) := by
      rcases le_or_gt (cutSum (splitPoint x F.root) (H.expand X.val.outside \ H.expand X.val.inside))
        (2+Retention.eta z) with le|lt
      · rw [ordinary D hx hz F.root X.val valid le]
        exact h'
      rcases min_le_iff.mp (B.deficient q X hi one lt) with full|enough
      · exact full
      linarith only [enough,bad]
    have extra := (le_max_right _ _).trans last
    linarith only [first,extra,bad]
  · change (1:ℝ) ≤ _
    rw [A.covers H S hx hz]
    exact (le_add_of_nonneg_right h).trans (le_add_of_nonneg_right h')

end Reservations.Purchase.Offer.PrimaryFlow
