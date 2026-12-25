import Reservations.CloudCycleLedger
import Reservations.CloudKruskalRefund

/-! # Cycle ledger after transfer to an arbitrary basis retaining the tests

The counting and face identities used by the cycle ledger depend on
the forest and on preservation of tests. They do not require the intact
strings of the two forests to agree.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}

namespace HeavyDirections
variable {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T}

theorem Transfer.full_cap (g : D.Transfer E) (G : Edges n) (K : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (E.held U) + (q.loss U - E.charged U) ≤
    D.testCharge G U + 2*q.loss U + q.extra U - D.bypassShare G K U +
      (Column.f:ℝ)*(E.untested U).card := by
  have he : E.testCharge G U = D.testCharge G U := by
    simp only [testCharge,weight,blockedCount,testSlot,g.same]
  have hb : E.bypassShare G K U = D.bypassShare G K U := by
    simp only [bypassShare,g.same]
  rw [← he,← hb]
  unfold charged
  split
  next hs =>
    have ha := E.clear_charge G K hx hq hj hu hs
    unfold oneBill at ha
    linarith only [ha]
  linarith only [E.held_consumption (fun _ => ∅) (fun _ => ∅) G K hx hq hj hu,
    E.per_untested (fun _ => ∅) (fun _ => ∅) hx hq hj hu]

end HeavyDirections

namespace BranchBatch
variable (M : q.BranchBatch H T J) (C : q.CycleSet J)
variable {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T}

theorem transfer_count_eq (g : D.Transfer E) (hs : D.Saturated) :
    (∑ U ∈ C.interior, ((E.untested U).card:ℝ)) =
      ∑ U ∈ C.interior, ((M.fiber U).card:ℝ) := by
  have eq := (C.restriction M.path.rel g.basis).1.equal_card
    (C.restriction M.path.rel M.path.base).1 (C.in_region.trans q.F_sub)
  have h := E.cycle_count C g.basis.sub
  simp only [g.same,eq] at h
  have t := D.sum_cycle_tested C M.path.base.sub M.path.keeps hs (fun _ _ => (1:ℝ))
  have f := M.cycle_fibers C (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at t f
  have count := congrArg (Nat.cast : ℕ → ℝ)
    (card_inter_add_card_sdiff (H ∩ C.pool) (q.trialEdges T J))
  rw [Nat.cast_add] at count
  linarith only [h,t,f,count]

theorem transfer_deficit (g : D.Transfer E) (hs : D.Saturated) :
    (∑ U ∈ (J ∩ q.ordinary) \ C.interior, testMass x U (D.tests U)) +
      (∑ U ∈ (J ∩ q.ordinary) \ C.interior, ∑ e ∈ M.fiber U, (1-q.cap e)) +
      (∑ U ∈ C.interior, testMass x U (E.held U)) = ∑ e ∈ F, (1-q.cap e) := by
  have sum := sum_fiberwise_of_maps_to (g:=M.pick)
    (fun e he => (M.valid e he).owner) (fun e => 1-q.cap e)
  rw [sum_sdiff_eq_sub C.in_subset,sum_sdiff_eq_sub C.in_subset,
    D.tested_loss M.path.keeps hs,D.cycle_tested_loss C M.path.base.sub M.path.keeps hs,
    M.cycle_fibers C,E.cycle_deficit C g.basis.sub]
  unfold fiber
  rw [sum]
  have a := sum_inter_add_sum_sdiff H (q.trialEdges T J) (fun e => 1-q.cap e)
  have b := sum_inter_add_sum_sdiff (H ∩ C.pool) (q.trialEdges T J) (fun e => 1-q.cap e)
  have c := sum_inter_add_sum_sdiff H C.pool (fun e => 1-q.cap e)
  have d := sum_inter_add_sum_sdiff F C.pool (fun e => 1-q.cap e)
  rw [C.unchanged M.path.rel M.path.base g.basis] at c
  linarith only [a,b,c,d]

theorem outside_transferred (D : q.OrientedBlock J H T) (G : Edges n)
    {E : q.HeavyDirections J F T} (g : D.dirs.Transfer E)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.dirs.Saturated) :
    (∑ e ∈ F, (1-q.cap e)) + M.outsideLoss +
      (∑ U ∈ (q.circuit J).interior, (q.loss U - E.charged U)) ≤
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      q.hardLoss J + ∑ U ∈ M.owners, M.shiftedDue U := by
  let C := q.circuit J
  let f (U) := D.dirs.testCharge G U + 2*q.loss U + q.extra U -
    D.dirs.bypassShare G D.bypass U
  have hs₁ : (∑ U ∈ ((J ∩ q.ordinary) \ C.interior),
      (testMass x U (D.dirs.tests U) + (∑ e ∈ M.fiber U, (1-q.cap e)) +
        (if U ∈ M.free then q.loss U else 0))) ≤
      ∑ U ∈ ((J ∩ q.ordinary) \ C.interior), (f U + M.due U) :=
    sum_le_sum fun _ hu => M.local_test D.dirs G D.bypass hx hq (mem_sdiff.mp hu).1
  have hs₂ : (∑ U ∈ C.interior, (testMass x U (E.held U) + (q.loss U - E.charged U))) ≤
      ∑ U ∈ C.interior, (f U + (Column.f:ℝ)*(E.untested U).card) :=
    sum_le_sum fun _ hu => g.full_cap G D.bypass hx hq M.path.rel.1 (C.in_subset hu)
  have eq : (((J ∩ q.ordinary) \ C.interior).filter (· ∈ M.free)) = M.outsideFree := by
    ext U
    simp only [mem_filter,mem_sdiff,outsideFree,free]
    tauto
  have hsum : (∑ U ∈ J ∩ q.ordinary, f U) =
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      q.hardLoss J := by
    rw [D.shared_total G hx M.path.rel.1,q.hard_eq M.path.rel,blockLosses,overcharge]
    simp only [f,OrientedBlock.bill,sum_add_distrib,sum_sub_distrib,← mul_sum]
    ring
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,eq,sum_add_distrib] at hs₁
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,M.transfer_count_eq C g hs] at hs₂
  have merge := (sum_sdiff C.in_subset (f:=f)).trans hsum
  have bill := M.transfer_deficit C g hs
  rw [M.shifted_total,outsideLoss]
  unfold C at hs₁ hs₂ merge bill
  linarith only [hs₁,hs₂,merge,bill]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.outside_transferred
