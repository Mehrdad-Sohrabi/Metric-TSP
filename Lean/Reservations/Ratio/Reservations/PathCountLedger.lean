import Reservations.PathDebitEdges

/-! # Reducing the full prescribed loss to counts in complex blocks -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

def hardLoss (J : Finset (Piece n)) := ∑ U ∈ J ∩ q.complexChildren, q.loss U

def relevant (J : Finset (Piece n)) := J ∈ q.cyclic ∧ q.active J ∧ q.complex J

theorem hard_eq (hh : q.relevant J) : q.hardLoss J = q.blockLosses J := by
  have he : J ∩ q.complexChildren = J ∩ q.ordinary := by
    refine Subset.antisymm (inter_subset_inter Subset.rfl (filter_subset _ _)) ?_
    intro U hu
    obtain ⟨ha,ho⟩ := mem_inter.mp hu
    exact mem_inter.mpr ⟨ha,mem_filter.mpr ⟨ho,J,hh.1,hh.2.2,ha⟩⟩
  rw [hardLoss,he,blockLosses]

theorem hard_total : (∑ J ∈ q.blocks.blocks, q.hardLoss J) = q.QC :=
  q.ord_sum (show q.complexChildren ⊆ q.ordinary from filter_subset _ _) _

theorem hard_nn (hx : x ∈ subtourLP n) (J) : 0 ≤ q.hardLoss J :=
  sum_nonneg fun _ hu => q.loss_nn hx (q.ordinary_final (mem_filter.mp (mem_inter.mp hu).2).1)

namespace BlockTrees
variable {q} (B : BlockTrees q)

def Priority := ∀ J ∈ q.blocks.blocks, q.First (B.heavy J) J
def remainingRank (J) := ((B.tree J \ B.heavy J).card:ℝ)
def countFee (J) :=
  if q.relevant J then B.remainingRank J + (q.strings J).card - 1 else 0
def contactCount := ∑ J ∈ q.blocks.blocks, B.countFee J

theorem remaining_eq (hj : J ∈ q.blocks.blocks) (t : Forest T (q.blockEdges J))
    (keeps : B.heavy J ⊆ T) : ((T \ B.heavy J).card:ℝ) = B.remainingRank J := by
  have h := q.basis_card hj t
  have h' := q.basis_card hj (B.best _ hj).toForest
  rw [remainingRank,card_sdiff_of_subset keeps,card_sdiff_of_subset (B.best _ hj).keeps,
    Nat.add_right_cancel (h.trans h'.symm)]

theorem active_of_nonempty (he : (B.heavy J).Nonempty) (hj : J ∈ q.blocks.blocks) :
    J ∈ q.cyclic ∧ q.active J := by
  obtain ⟨e,he⟩ := he
  have h := (B.basis J hj).sub he
  obtain ⟨_,i,j,rfl,ho,_⟩ := mem_filter.mp (mem_inter.mp h).1
  have hu := (q.block_mem.mp (mem_inter.mp h).2).2.1
  exact ⟨q.ordinary_cyclic hj hu ho,_,mem_inter.mpr ⟨hu,ho⟩⟩

theorem count_block (hx : x ∈ subtourLP n) (hq : q.Full) (hp : B.Priority)
    (ht : Forest T q.F) (hs : B.fixed ⊆ T) (hj : J ∈ q.blocks.blocks) :
    B.prescribedLoss J ≤ q.award (q.portion T J) J + q.blockLosses J + q.overcharge J +
      q.hardLoss J + 2*Incidence.paperPolicy.f*B.countFee J := by
  have t := q.portion_forest ht hj
  have k := B.fixed_on hs hj
  unfold countFee
  split
  next h =>
    have hb := q.fixed_charge hx hq h.1 (hp J hj) t k
    rw [award,ite_eq_left h.1,q.hard_eq h,prescribedLoss]
    rw [B.remaining_eq hj t k] at hb
    linarith only [hb]
  next hn =>
    have hu : B.untested T J = ∅ := by
      unfold untested
      refine sdiff_eq_empty_iff_subset.mpr ?_
      intro e he
      obtain ⟨hc,ha⟩ := B.active_of_nonempty ⟨e,he⟩ hj
      exact (q.all_tried hc ha (fun hh => hn ⟨hc,ha,hh⟩) (hp J hj) t k).2 he
    have hb := B.credited hx hj T
    rw [unrecovered,hu,sum_empty] at hb
    linarith only [hb,q.hard_nn hx J]

theorem counted (hx : x ∈ subtourLP n) (hq : q.Full) (hp : B.Priority)
    (ht : Forest T q.F) (hs : B.fixed ⊆ T) :
    (∑ e ∈ B.fixed, (1-q.cap e)) ≤ q.target (q.portion T) + q.QO +
      (∑ V ∈ q.final, q.heavyInc V) + q.QC + 2*Incidence.paperPolicy.f*B.contactCount := by
  have h := sum_le_sum (s := q.blocks.blocks) (fun J hj => B.count_block hx hq hp ht hs hj)
  simp only [sum_add_distrib,q.loss_total,q.extra_total,q.hard_total,← mul_sum] at h
  rw [B.fixed_sum]
  exact h

theorem remaining_bound (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    B.completionLoss J - q.deficiency J ≤ rankCost q J := by
  by_cases ha : q.active J
  · have h : B.completionLoss J ≤ B.remainingRank J := by
      rw [remainingRank,← mul_one ((B.tree J \ B.heavy J).card:ℝ),← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun _ _ => sub_le_self _ (q.cap_nn hx _)
    have ht := q.completion_rank hj ha (B.basis _ (mem_filter.mp hj).1)
      (B.best _ (mem_filter.mp hj).1).toForest (B.best _ (mem_filter.mp hj).1).keeps
    refine (sub_le_self _ (le_max_right _ _)).trans (h.trans ?_)
    exact Nat.cast_le.mpr ht
  have hn : B.prescribedLoss J = 0 := by
    have e : B.heavy J = ∅ := not_nonempty_iff_eq_empty.mp fun he =>
      ha (B.active_of_nonempty he (mem_filter.mp hj).1).2
    simp [prescribedLoss,e]
  have h := B.cyclic_loss hx hj
  rw [B.loss_split (mem_filter.mp hj).1,hn,adjustment,ite_eq_right ha] at h
  have he : 0 ≤ q.deficiency J := le_max_right _ _
  linarith only [h,he,le_max_right (B.capTotal J-1) 0]

theorem residual_bound (hx : x ∈ subtourLP n) : B.residualCost ≤ q.terminalRank :=
  sum_le_sum fun _ hj => B.remaining_bound hx hj

end BlockTrees

end Reservations.Bands.Region.Schedule
