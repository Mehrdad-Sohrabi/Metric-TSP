import Reservations.PairKruskal
/-! Two ways to use an LP subtour cut. If a pair sends more than two
units into the piece, charge its excess directly. If each pair uses
only one end, adjoin those ends and apply the subtour constraint to
the enlarged set. These two kinds of demand can coexist. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
set_option maxHeartbeats 850000
variable {n : ℕ} {x : Vec n} {ι : Type} {A : Finset ι} {B U : ι → Piece n}
  {K : Piece n} {p : ι → ℝ}

theorem cut_union (hx : x ∈ subtourLP n)
    (dis : (A : Set ι).PairwiseDisjoint U) :
    cutSum x (A.biUnion U) ≤ ∑ i ∈ A, cutSum x (U i) := by
  induction A using Finset.induction_on with
  | empty => simp [cutSum,cutEdges]
  | @insert i A hi ih =>
    have d : Disjoint (U i) (A.biUnion U) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact dis (mem_insert_self ..) (mem_insert_of_mem hj) (fun eq => hi (eq ▸ hj))
    have sub : (A : Set ι).PairwiseDisjoint U :=
      fun _ ha _ hb => dis (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    rw [biUnion_insert,sum_insert hi]
    linarith only [ih sub,cutSum_add_cutSum_of_disjoint x d,
      pairSum_nonneg hx.1 (U i) (A.biUnion U)]

theorem enlarged (hx : x ∈ subtourLP n) (hn : K.Nonempty) (ho : K ≠ univ)
    (sep : (A : Set ι).PairwiseDisjoint B) (away : ∀ i ∈ A, Disjoint (B i) K)
    (sub : ∀ i ∈ A, U i ⊆ B i)
    (rule : ∀ i ∈ A, p i + 2 ≤ pairSum x (U i) K ∨
      (¬ B i ⊆ U i) ∧ p i ≤ 2 * pairSum x (U i) K - cutSum x (U i)) :
    (∑ i ∈ A, p i) ≤ cutSum x K - 2 := by
  have dis : (A : Set ι).PairwiseDisjoint U :=
    fun i hi j hj ne => (sep hi hj ne).mono (sub i hi) (sub j hj)
  have outside : Disjoint (A.biUnion U) K := by
    rw [disjoint_biUnion_left]
    exact fun i hi => (away _ hi).mono_left (sub _ hi)
  have tot : pairSum x (A.biUnion U) K = ∑ i ∈ A, pairSum x (U i) K := by
    rw [pairSum,sum_biUnion dis]
    rfl
  by_cases direct : ∃ i ∈ A, p i + 2 ≤ pairSum x (U i) K
  · obtain ⟨i,hi,h⟩ := direct
    have each (j) (hj : j ∈ A) : 0 ≤ pairSum x (U j) K - p j := by
      rcases rule j hj with h|⟨_,h⟩
      · linarith only [h]
      have incl : K ⊆ (U j)ᶜ :=
        fun _ hu => mem_compl.mpr fun ht => disjoint_left.mp (away j hj) (sub j hj ht) hu
      have cap : pairSum x (U j) K ≤ cutSum x (U j) := by
        rw [cutSum_eq_pairSum]
        exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg incl fun _ _ _ => hx.1 _
      linarith only [h,cap]
    have mid := single_le_sum (f:=fun j => pairSum x (U j) K - p j) each hi
    have all : pairSum x (A.biUnion U) K ≤ cutSum x K := by
      rw [cutSum_eq_pairSum,pairSum_comm x K]
      have incl : A.biUnion U ⊆ Kᶜ :=
        fun _ hu => mem_compl.mpr (disjoint_left.mp outside hu)
      exact sum_le_sum_of_subset_of_nonneg incl fun _ _ _ => sum_nonneg fun _ _ => hx.1 _
    rw [sum_sub_distrib] at mid
    linarith only [all,tot,h,mid]
  have side (i) (hi : i ∈ A) := (rule i hi).resolve_left (fun h => direct ⟨i,hi,h⟩)
  have proper : A.biUnion U ∪ K ≠ univ := by
    rcases A.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simpa using ho
    obtain ⟨a,ha,off⟩ := not_subset.mp (side i hi).1
    intro eq
    have hit : a ∈ A.biUnion U ∪ K := eq.symm ▸ mem_univ _
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp ((mem_union.mp hit).resolve_right
      (disjoint_left.mp (away i hi) ha))
    by_cases e : i = j
    · exact off (e.symm ▸ hj')
    exact disjoint_left.mp (sep hi hj e) ha (sub j hj hj')
  have lower := hx.2.2 _ (hn.mono (subset_union_right (s₁:=A.biUnion U))) proper
  have rate := sum_le_sum (s:=A) fun i hi => (side i hi).2
  rw [sum_sub_distrib,← mul_sum] at rate
  linarith only [rate,tot,lower,cut_union hx dis,cutSum_add_cutSum_of_disjoint x outside]

theorem unit_price {price floor p mass cut deficit balance : ℝ}
    (wp : 0 < price) (hw : price ≤ floor) (hd : 0 ≤ deficit) (hb : 0 ≤ balance)
    (enough : price * 0.025 * (0.332 - 2 * deficit) ≤
      price * 0.025 * (2 * mass - cut) + 2 * balance)
    (upper : p ≤ price * (0.062563 - 0.519 * deficit) - 19.66 * balance)
    (pos : 0 < p) :
    p / 18.55 / (floor * 0.0105) ≤ 2 * mass - cut := by
  have d := mul_nonneg wp.le hd
  have val : p ≤ 18.55 * (price * 0.0105) * (2 * mass - cut) := by
    linarith only [enough,upper,wp,d,hb]
  have nn : 0 ≤ 2 * mass - cut := by
    by_contra! neg
    exact pos.not_ge (val.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg.le))
  rw [div_le_iff₀ (mul_pos (wp.trans_le hw) (by norm_num)),div_le_iff₀ (by norm_num)]
  linarith only [val,mul_le_mul_of_nonneg_right hw nn]

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.enlarged
#print axioms Reservations.Manuscript.Sparse.Shore.unit_price
