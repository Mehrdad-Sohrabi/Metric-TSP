import Reservations.SpokeAdvanceEarlyLayers

/-! Every early charge, every active spoke loss, and the credit for
untouched components fit together in the same raw prefix comparison. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Early
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 1700000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i r : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
  {U V K : Piece n} {S : Finset (Fin L.m)}
variable [NeZero n] (A : ∀ j, Board L j)
  (P : Spokes.Partition (Thresholds.events L J)) (hT : Bands.Greedy L.priorityKey T)

include hT in
theorem joint_pieces (ht : 0 < t) :
    ∃ B O, L.PrefixPieces T t B O ∧ L.clearPrice t / 2 +
      Thresholds.credit P (liveLosses A) t + charge L t ≤ prefixRent c x t B O := by
  by_cases hit : ∃ i, live L t i
  · obtain ⟨i,hi,_⟩ := hit
    have zero : Thresholds.credit P (liveLosses A) t = 0 := sum_eq_zero fun z hz =>
      ite_eq_right fun q => disjoint P (mem_product.mp hz).2 q hi
    rw [zero,add_zero,charge]
    refine together_rent hT hi ?_
    intro r hr
    obtain ⟨w,hs⟩ := (mem_filter.mp hr).2
    exact ⟨one_level w.band hi.band,hs⟩
  have zero : univ.filter (live L t) = ∅ :=
    eq_empty_of_forall_notMem fun i hi => hit ⟨i,(mem_filter.mp hi).2⟩
  rw [charge,zero,sum_empty,zero_div,add_zero]
  exact both_credits A P hT ht

include hT in
theorem integral (W : Realized L T) (hc : IsMetric c) :
    Thresholds.worth P (liveLosses A) ≤ priceSlack W - L.joint hc - credit L := by
  let S := (Thresholds.grid P ∪ L.complete hc) ∪ grid L
  have nns : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact (mem_union.mp h).elim (Thresholds.grid_nn P hc t) (L.complete_nn hc t)
    exact grid_nn L t h
  have sub : L.complete hc ⊆ S := subset_union_right.trans subset_union_left
  have points : L.points ⊆ S := subset_union_left.trans sub
  have sg : Thresholds.grid P ⊆ S := subset_union_left.trans subset_union_left
  obtain ⟨w,hw,h0,hs⟩ := d.weights S nns
  have paid := W.integrated_pieces
    (credit := fun t => L.clearPrice t / 2 + Thresholds.credit P (liveLosses A) t + charge L t)
    points hw h0 hs (fun t _ ht => joint_pieces A P hT ht) hT
  simp only [mul_add,sum_add_distrib] at paid
  rw [Thresholds.layer_total P (liveLosses A) sg hs,total (L:=L) subset_union_right hs] at paid
  unfold priceSlack
  linarith only [paid,Persistence.cap_bound L hc sub hw h0 hs]

end Reservations.Assembly.Discount.Cutoff.Early
#print axioms Reservations.Assembly.Discount.Cutoff.Early.integral
