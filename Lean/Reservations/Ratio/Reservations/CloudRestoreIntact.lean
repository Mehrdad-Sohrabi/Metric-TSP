import Reservations.CloudRestoreStock

/-! Reduction of the block estimate to one principal component. -/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [∀ q, DecidableEq (V q)]
   (A : PrimaryFlow F x c s) (D : Diagram F H)

theorem intact_limit (hx : x ∈ subtourLP n) {U M : Finset (Cities n)} (sep : Disjoint U M)
    (together : ∀ v ∈ M, ∀ w ∈ M, A.Together D U v w) :
    A.GroupLimit D U
      (max 0 (cutSum (splitPoint x F.root) U - pairSum (splitPoint x F.root) U M - 1)) := by
  let b := cutSum (splitPoint x F.root) U - pairSum (splitPoint x F.root) U M
  have far {R : Finset (Heads.Outside U)} (disj : Disjoint (Heads.ground U R) M) :
      pairSum (splitPoint x F.root) (Heads.ground U R) U ≤ b := by
    have sub : Heads.ground U R ∪ M ⊆ Uᶜ := by
      intro v hv
      exact mem_compl.mpr fun h => (mem_union.mp hv).elim
        (disjoint_left.mp (Heads.ground_sep U R) h) (disjoint_left.mp sep h)
    have hi : pairSum (splitPoint x F.root) U (Heads.ground U R ∪ M) ≤
        pairSum (splitPoint x F.root) U Uᶜ := by
      refine sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg sub ?_
      exact fun _ _ _ => (split_feasible hx F.root).1 _
    rw [pairSum_union_right _ _ disj,← cutSum_eq_pairSum] at hi
    rw [pairSum_comm]
    exact le_sub_iff_add_le.mpr hi
  by_cases h : M.Nonempty
  · obtain ⟨w,hw⟩ := h
    let a : Heads.Outside U := ⟨w,mem_compl.mpr (fun g => disjoint_left.mp sep g hw)⟩
    refine ⟨0,b,{a},by simp [b],by simp,?_⟩
    intro R remote
    apply far
    refine disjoint_left.mpr fun v hv hM => ?_
    obtain ⟨j,hj⟩ := (Heads.ground_mem U).mp hv
    exact remote ⟨v,j⟩ hj a (mem_singleton_self _) (together v hM w hw)
  refine ⟨0,b,∅,by simp [b],by simp,fun R _ => far ?_⟩
  rw [not_nonempty_iff_eq_empty.mp h]
  exact disjoint_empty_right _

end Reservations.Purchase.Offer.PrimaryFlow
#print axioms Reservations.Purchase.Offer.PrimaryFlow.intact_limit
