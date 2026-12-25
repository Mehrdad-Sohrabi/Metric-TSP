import Reservations.SoftNextDirectCost

/-! # Arithmetic of the one-isolate six-terminal case -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}

theorem CycleSet.live_zero (C : q.CycleSet J) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (hz : q.cycles J = 0) : (C.liveStrings H).card = 0 := by
  have eq : H = q.heavyPool J := eq_of_subset_of_card_le hh.sub (by
    have := q.cycles_eq hj hh
    omega)
  have sub : C.pool ⊆ H := by rw [eq];exact C.sub
  have ac := isAcyclic_of_subset sub hh.acyclic
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro D h
  obtain ⟨_,u,hu⟩ := mem_filter.mp h
  obtain ⟨_,v,i,j,rfl,rfl,e⟩ := mem_filter.mp (mem_inter.mp (mem_inter.mp hu).2).1
  exact C.solid _ (edgeGraph_adj.mp e).1 (isAcyclic_iff_forall_adj_isBridge.mp ac e)

theorem six_limits {m z F b s L Q : ℕ} (D : LiveData 6 m 1 2 z F b s L Q)
    (z0 : z=0 → L=0)
    (test : HeightTest 6 m 1 2 z F L Q)
    (direct : F+s ≤ z+8)
    (joint : F+m+s ≤ z+13) :
    m = 6 ∧ 1 ≤ z ∧ z ≤ 2 ∧ F+s = z+7 ∧ s ≤ 1 ∧ L = 1+s ∧ Q = L ∧ (s = 0 → z=1) := by
  have tr := D.trial
  have ch := D.large
  have su := D.support
  have ra := D.rank
  have lv := D.live
  have mk := D.marks
  have co := D.contact
  have ch' := D.charged
  have hi := D.high
  have mid := D.middle
  unfold shiftedMarks at tr hi mid
  unfold HeightTest at test
  have m6 : m = 6 := by
    by_contra h
    rcases test with test|test <;> omega
  subst m
  rcases test with test|test <;> omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.six_limits
