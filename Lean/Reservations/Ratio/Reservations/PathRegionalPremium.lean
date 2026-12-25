import Reservations.PathOmittedFunding
import Reservations.PathRegionalDebits

/-!
# Section 6.4, regional premiums and the prepayment credit

The charges from each block use only its own omitted heavy edges.
No omitted label appears in the prescribed basis or in a second block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Residual
open Paths.Polygon.Problem Paths.Search
set_option maxHeartbeats 2600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {T : Labels q.final.card} {J : Finset (Piece n)}

theorem pool_union : q.blocks.blocks.biUnion q.heavyPool = q.heavyEdges := by
  ext e
  rw [mem_biUnion]
  refine ⟨fun ⟨_,_,he⟩ => (mem_inter.mp he).1,fun he => ?_⟩
  have hf : e ∈ q.F := (mem_filter.mp he).1
  rw [← q.block_partition] at hf
  obtain ⟨J,hj,he'⟩ := mem_biUnion.mp hf
  exact ⟨J,hj,mem_inter.mpr ⟨he,he'⟩⟩

theorem pool_disjoint : (↑q.blocks.blocks : Set _).PairwiseDisjoint q.heavyPool :=
  fun _ hj _ hk hne => (q.disjoint_blocks hj hk hne).mono inter_subset_right inter_subset_right

variable {q} (B : q.BlockTrees)

theorem BlockTrees.fixed_disjoint : (↑q.blocks.blocks : Set _).PairwiseDisjoint B.heavy :=
  fun _ hj _ hk hne => (B.disjoint hj hk hne).mono (B.best _ hj).keeps (B.best _ hk).keeps

theorem BlockTrees.unfixed_sum (v : Label q.final.card → ℝ) :
    (∑ J ∈ q.blocks.blocks, ∑ e ∈ q.heavyPool J \ B.heavy J, v e) =
    ∑ e ∈ q.heavyEdges \ B.fixed, v e := by
  rw [sum_sdiff_eq_sub B.fixed_supported,← q.pool_union,BlockTrees.fixed,
    sum_biUnion q.pool_disjoint,sum_biUnion B.fixed_disjoint,← sum_sub_distrib]
  exact sum_congr rfl fun J hj => sum_sdiff_eq_sub (B.basis J hj).sub

namespace RegionalDirections
variable {B} (A : RegionalDirections B T) (G : Edges n)
  (Q : Book q.F q.U) (l : Label q.final.card → Label n)

def funded := ∀ J, ∀ hj : J ∈ q.cyclic, Nonempty ((A.blocks J hj).Payers Q)
def priorAt (J) := if hj : J ∈ q.cyclic then (A.blocks J hj).preSaving G Q l else 0
def preSaving := ∑ J ∈ q.blocks.blocks, A.priorAt G Q l J

theorem each_premium (hx : x ∈ subtourLP n) (hq : q.Full) (hf : A.funded Q)
    (hj : J ∈ q.blocks.blocks) :
    (∑ e ∈ B.heavy J, Q.correction x e (l e)) + A.priorAt G Q l J ≤
      ρ * ((A.blockBill G J).net + q.blockLosses J + q.hardLoss J + q.overcharge J) +
      ∑ e ∈ q.heavyPool J \ B.heavy J, Q.available x e := by
  rw [blockBill,priorAt]
  by_cases hc : J ∈ q.cyclic
  · rw [dite_eq_left hc,dite_eq_left hc]
    exact (Classical.choice (hf J hc)).premium G l hx hq hc (B.basis J hj).sub
  have he := (B.basis J hj).sub
  rw [q.without_ordinary hj hc,subset_empty] at he
  have h₁ : 0 ≤ q.blockLosses J := sum_nonneg fun _ hu =>
    q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  have h₂ : 0 ≤ q.overcharge J := sum_nonneg fun _ _ => q.extra_nn _
  rw [dite_eq_right hc,dite_eq_right hc,he,q.without_ordinary hj hc,empty_sdiff,
      sum_empty,sum_empty,TestBill.empty_net,zero_add,zero_add,add_zero]
  exact mul_nonneg rho_nn (add_nonneg (add_nonneg h₁ (q.hard_nn hx J)) h₂)

theorem regional_premium (hx : x ∈ subtourLP n) (hq : q.Full) (hf : A.funded Q) :
    (∑ e ∈ B.fixed, Q.correction x e (l e)) + A.preSaving G Q l ≤
      ρ * ((A.regionBill G).net + q.QO + q.QC + ∑ U ∈ q.final, q.heavyInc U) +
      ∑ e ∈ q.heavyEdges \ B.fixed, Q.available x e := by
  have h := sum_le_sum (s := q.blocks.blocks) fun _ hj => A.each_premium G Q l hx hq hf hj
  simp only [sum_add_distrib,← mul_sum,q.loss_total,q.hard_total,q.extra_total,B.unfixed_sum] at h
  rw [BlockTrees.fixed,sum_biUnion B.fixed_disjoint,regionBill,TestBill.net_total]
  exact h

end RegionalDirections
end Reservations.Bands.Region.Schedule
