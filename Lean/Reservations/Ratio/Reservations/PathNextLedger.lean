import Reservations.PathNextBatch

/-!
# §6.7. Repricing by actual assigned deficits and free incidences

A vertex with two assigned failures has no remaining tested neighbour.
A vertex with no assigned failure can use the second incidence in the
interval budget, even if a neighbouring owner has a failed test there.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace MissBatch
variable (M : q.MissBatch H T J)

theorem local_test (D : q.HeavyDirections J H T) (G : Edges n) (K : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (D.tests U) + (∑ e ∈ M.fiber U, (1-q.cap e)) +
      (if U ∈ M.free then q.loss U else 0) ≤
      D.testCharge G U + 2*q.loss U + q.extra U - D.bypassShare G K U + M.due U := by
  have hj := M.path.g.rel.1
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  by_cases h : U ∈ M.owners
  · rw [ite_eq_right (show U ∉ M.free from fun he => (mem_sdiff.mp he).2 h),add_zero]
    rcases M.split h with ⟨e,he⟩|⟨e,f,hne,he⟩
    · have a := (M.assigned (show e ∈ M.fiber U by rw [he];simp)).toArrowMiss
      have ht := a.one_site D G K hx hq hu
      rw [ite_eq_left rfl] at ht
      rw [M.fee_one he,he,sum_singleton,cap,q.oriented_mass a.labelEq,← face]
      linarith only [ht]
    have a := (M.assigned (show e ∈ M.fiber U by rw [he];simp)).toArrowMiss
    have b := (M.assigned (show f ∈ M.fiber U by rw [he];simp)).toArrowMiss
    have empty : D.tests U = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun Z hz => ?_
      have hZ := D.held_sub U (mem_inter.mp hz).1
      rw [a.full_pair b hne,mem_insert,mem_singleton] at hZ
      exact hZ.elim (fun w => a.absent D (w ▸ hz)) (fun w => b.absent D (w ▸ hz))
    have hh := D.test_debit G K hx hq hj hu
    have hs := q.extra_le hj (mem_inter.mp hu).1 (mem_inter.mp hu).2
    rw [a.full_pair b hne,sum_pair (a.different b hne)] at hs
    rw [HeavyDirections.testSlot,empty,sum_empty,ite_eq_right Finset.not_nonempty_empty] at hh
    rw [empty,M.fee_pair hne he,he,sum_pair hne,cap,cap,q.oriented_mass a.labelEq,
      q.oriented_mass b.labelEq]
    unfold face
    linarith only [hs,hh]
  have he : M.fiber U = ∅ := not_nonempty_iff_eq_empty.mp fun h' => h (mem_filter.mpr ⟨hu,h'⟩)
  have hs := D.increment_capacity hj hu
  have ht : D.testSlot U ≤ 1 := by rw [HeavyDirections.testSlot];split <;> norm_num
  have hh : 0 ≤ ∑ Y ∈ D.untested U, surcharge x Y := sum_nonneg fun _ _ => surcharge_nn _
  rw [due,he,sum_empty,sum_empty,ite_eq_left (show U ∈ M.free from mem_sdiff.mpr ⟨hu,h⟩)]
  linarith only [D.test_debit G K hx hq hj hu,hs,hh,mul_le_mul_of_nonneg_right ht hn]

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.local_test
