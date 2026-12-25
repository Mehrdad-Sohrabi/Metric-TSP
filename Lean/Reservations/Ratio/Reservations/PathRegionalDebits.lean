import Reservations.PathOrientedBlock

/-!
# Section 6.4, discharging the regional prescription deficit

A regional plan is a choice of orientation and assignment at each
cyclic block. Bridge blocks have no heavy edges. Each ordinary child
and each heavy increment are charged in exactly one block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Residual Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {T : Labels q.final.card} {J : Finset (Piece n)}

def TestBill.empty : TestBill := ⟨0,0,0,0,0⟩

theorem TestBill.empty_net : TestBill.empty.net = 0 := by
  simp [empty,net,shared,unblocked]

structure RegionalDirections (B : q.BlockTrees) (T : Labels q.final.card) where
  tree : Forest T q.F
  extendsFixed : B.fixed ⊆ T
  blocks : ∀ J ∈ q.cyclic, q.OrientedBlock J (B.heavy J) (q.portion T J)

namespace RegionalDirections
variable {B : q.BlockTrees}

theorem exists_of_priority (hp : B.Priority) (ht : Forest T q.F) (hs : B.fixed ⊆ T)
    (main : Finset (Piece n) → Piece n → Finset (Piece n))
    (bypass : Finset (Piece n) → Finset (Piece n)) :
    Nonempty (RegionalDirections B T) := by
  have h (J) (hj : J ∈ q.cyclic) : Nonempty (q.HeavyDirections J (B.heavy J) (q.portion T J)) :=
    q.directions_exist hj (hp J (mem_filter.mp hj).1) (q.portion_forest ht (mem_filter.mp hj).1)
      (B.fixed_on hs (mem_filter.mp hj).1)
  exact ⟨⟨ht,hs,fun J hj => OrientedBlock.plain (Classical.choice (h J hj)) (main J) (bypass J)⟩⟩

variable (A : RegionalDirections B T) (G : Edges n)

def blockBill (J) := if hj : J ∈ q.cyclic then (A.blocks J hj).bill G else TestBill.empty
def regionBill := TestBill.total q.blocks.blocks (A.blockBill G)

theorem each_block (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.blocks.blocks) :
    B.prescribedLoss J ≤ (A.blockBill G J).net + q.blockLosses J + q.hardLoss J +
      q.overcharge J + 2*(Column.f:ℝ)*(if J ∈ q.cyclic then q.skipSlots (B.heavy J) J else 0) := by
  rw [blockBill]
  by_cases hc : J ∈ q.cyclic
  · rw [dite_eq_left hc,ite_eq_left hc]
    exact (A.blocks J hc).block_cost G hx hq hc
  have he := (B.basis J hj).sub
  rw [q.without_ordinary hj hc,subset_empty] at he
  have h₁ : 0 ≤ q.blockLosses J := sum_nonneg fun _ hu =>
    q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  have h₂ : 0 ≤ q.overcharge J := sum_nonneg fun _ _ => q.extra_nn _
  rw [dite_eq_right hc,ite_eq_right hc,BlockTrees.prescribedLoss,he,sum_empty,TestBill.empty_net,mul_zero]
  linarith only [h₁,h₂,q.hard_nn hx J]

theorem region_cost (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ e ∈ B.fixed, (1-q.cap e)) ≤
      (A.regionBill G).net + q.QO + q.QC + (∑ U ∈ q.final, q.heavyInc U) +
      2*(Column.f:ℝ)*B.skipCount := by
  have h := sum_le_sum (s := q.blocks.blocks) fun _ hj => A.each_block G hx hq hj
  simp only [sum_add_distrib,← mul_sum,q.loss_total,q.hard_total,q.extra_total] at h
  rw [B.fixed_sum,regionBill,TestBill.net_total]
  have he : (∑ J ∈ q.blocks.blocks, if J ∈ q.cyclic then q.skipSlots (B.heavy J) J else 0) =
      B.skipCount := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show q.cyclic ⊆ q.blocks.blocks from
      filter_subset _ _)]
    rfl
  rwa [he] at h

theorem regional_weight (hx : x ∈ subtourLP n) :
    (A.regionBill G).unblocked =
      ∑ J ∈ q.cyclic.attach, ∑ U ∈ J.val ∩ q.ordinary, (A.blocks J.val J.property).dirs.weight G U := by
  let b := A.blockBill G
  have he : (A.regionBill G).unblocked = ∑ J ∈ q.blocks.blocks, (b J).unblocked := by
    simp only [b,regionBill,TestBill.total,TestBill.unblocked,sum_sub_distrib]
  rw [he]
  have hs : q.cyclic ⊆ q.blocks.blocks := filter_subset _ _
  rw [← sum_subset hs (f := fun J => (b J).unblocked) (fun J _ hJ => by
    simp [b,blockBill,hJ,TestBill.unblocked,TestBill.empty]),← sum_attach]
  refine sum_congr rfl fun J _ => ?_
  simp only [b,blockBill,dite_eq_left J.property]
  exact (A.blocks J.val J.property).weight_total G hx J.property

end RegionalDirections
end Reservations.Bands.Region.Schedule
