import Reservations.CyclicLedger
import Reservations.PathFinalKit
import Reservations.PathRestrict

/-! # The exact deficits not covered by an ordinary test -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T : Labels q.final.card}

theorem ordinary_cyclic (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) (ho : U ∈ q.ordinary) :
    J ∈ q.cyclic := by
  obtain ⟨D,hd,h⟩ := q.ordinary_block ho
  rwa [q.ordinary_unique hj (mem_filter.mp hd).1 hu h ho]

theorem without_ordinary (hj : J ∈ q.blocks.blocks) (hn : J ∉ q.cyclic) :
    q.heavyPool J = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hh,h⟩ := mem_inter.mp he
  obtain ⟨_,i,j,rfl,ho,_⟩ := mem_filter.mp hh
  exact hn (q.ordinary_cyclic hj (q.block_mem.mp h).2.1 ho)

namespace BlockTrees

variable {q} (B : BlockTrees q)

def untested (T : Labels q.final.card) (J : Finset (Piece n)) :=
  B.heavy J \ q.trialEdges (q.portion T J) J

def unrecovered (T : Labels q.final.card) (J : Finset (Piece n)) :=
  ∑ e ∈ B.untested T J, (1-q.cap e)

def untestedBill (T : Labels q.final.card) := ∑ J ∈ q.blocks.blocks, B.unrecovered T J

def residualCost := ∑ J ∈ q.cyclic, (B.completionLoss J - q.deficiency J)

theorem credited (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) (T) :
    B.prescribedLoss J ≤ q.award (q.portion T J) J + q.blockLosses J +
      q.overcharge J + B.unrecovered T J := by
  rw [award]
  split
  next hh =>
    have h := q.tested_le hx hj (inter_subset_right
      (s₁ := B.heavy J) (s₂ := q.trialEdges (q.portion T J) J))
    rw [prescribedLoss,← sum_inter_add_sum_sdiff (B.heavy J)
      (q.trialEdges (q.portion T J) J) (fun i => 1-q.cap i),opportunities,unrecovered,untested]
    linarith only [h,le_max_left
      ((∑ U ∈ J, q.prize (q.portion T J) J U) - q.overcharge J)
      (∑ U ∈ J, min Incidence.paperPolicy.f (q.prize (q.portion T J) J U))]
  next hn =>
    have hh := (B.basis J hj).sub
    rw [q.without_ordinary hj hn,subset_empty] at hh
    rw [prescribedLoss,unrecovered,untested,hh,empty_sdiff,sum_empty]
    have h₁ : 0 ≤ q.blockLosses J := sum_nonneg fun _ hu =>
      q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
    have h₂ : 0 ≤ q.overcharge J := sum_nonneg fun _ _ => q.extra_nn _
    linarith only [h₁,h₂]

theorem fixed_sum :
    (∑ e ∈ B.fixed, (1-q.cap e)) = ∑ J ∈ q.blocks.blocks, B.prescribedLoss J := by
  have h : (↑q.blocks.blocks : Set _).PairwiseDisjoint B.heavy :=
    fun _ hj _ hk hn => (B.disjoint hj hk hn).mono (B.best _ hj).keeps (B.best _ hk).keeps
  rw [fixed,sum_biUnion h]
  rfl

theorem lower_tests (hx : x ∈ subtourLP n) (T) :
    (∑ e ∈ B.fixed, (1-q.cap e)) ≤ q.target (q.portion T) + q.QO +
      (∑ V ∈ q.final, q.heavyInc V) + B.untestedBill T := by
  have h := sum_le_sum (s := q.blocks.blocks) (fun J hj => B.credited hx hj T)
  simp only [sum_add_distrib,q.loss_total,q.extra_total] at h
  rw [B.fixed_sum]
  exact h

theorem bill_left (hx : x ∈ subtourLP n) :
    q.attachmentCount + (∑ e ∈ B.all, (1-q.cap e)) ≤
    2*q.steps.card + q.D/2 + (∑ e ∈ B.fixed, (1-q.cap e)) + B.residualCost := by
  have h : (∑ J ∈ q.blocks.blocks, B.loss J) ≤
      (∑ J ∈ q.blocks.blocks, q.deficiency J) + (∑ J ∈ q.blocks.blocks, B.prescribedLoss J) +
        B.residualCost := by
    rw [residualCost,cyclic,sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro J hj
    split
    · rw [B.loss_split hj]
      exact le_of_eq (by ring)
    next hn =>
      have h' := (B.basis J hj).sub
      rw [q.without_ordinary hj (fun h => hn (mem_filter.mp h).2),subset_empty] at h'
      rw [prescribedLoss,h',sum_empty,add_zero,add_zero]
      exact B.bridge_loss hx hj hn
  rw [all,sum_biUnion B.disjoint,B.fixed_sum,attachmentCount]
  unfold loss at h
  linarith only [h,q.deficiency_budget hx]

end BlockTrees

end Reservations.Bands.Region.Schedule
