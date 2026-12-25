import Reservations.PathTriadChord

/-!
# Charging the two failed edges at their common ordinary vertex
First separate the tested part of the original basis, retaining its
exact test directions and bypass deductions. The common vertex has
no tests and hence still has its whole incidence available.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees} {e : Label q.final.card}

namespace HeavyDirections
variable (D : q.HeavyDirections J H T)

theorem tested_edge (hk : H ⊆ T) (he : e ∈ H) (hv : D.peer e ∈ D.chosen (D.owner e)) :
    e ∈ q.trialEdges T J := by
  have ha := D.admissible _ hv
  exact mem_filter.mpr ⟨hk he,_,_,ha,D.actual e he⟩

theorem tested_loss (hk : H ⊆ T) (hs : D.Saturated) :
    (∑ U ∈ J ∩ q.ordinary, testMass x U (D.tests U)) =
      ∑ e ∈ H ∩ q.trialEdges T J, (1-q.cap e) := by
  have h := D.sum_held (fun U V => if V ∈ D.chosen U then face x U V else 0)
  unfold testMass tests
  simp only [← sum_filter,filter_mem_eq_inter] at h
  rw [h]
  have eq : (H.filter fun e => D.peer e ∈ D.chosen (D.owner e)) = H ∩ q.trialEdges T J := by
    ext e
    rw [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,D.tested_edge hk h.1 h.2⟩,fun h => ⟨h.1,hs e h.1 h.2⟩⟩
  rw [eq]
  refine sum_congr rfl fun e he => ?_
  rw [cap,q.oriented_mass (D.actual e (mem_inter.mp he).1)]
  rfl

theorem free_tests (L : q.SingleLink H T J U W) (hd : 2 ≤ (H \ q.trialEdges T J).card) :
    D.tests U = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun V hv => ?_
  obtain ⟨hv,h⟩ := mem_inter.mp hv
  obtain ⟨e,he,rfl,rfl⟩ := D.held_mem.mp hv
  have hu : e ∈ q.linksAt H (D.owner e) := mem_filter.mpr ⟨he,by rw [D.actual e he]; simp⟩
  rw [← (L.double hd).2] at hu
  exact (mem_sdiff.mp hu).2 (D.tested_edge L.keeps he h)

theorem debit_away (G : Edges n) (M : Finset (Piece n)) (hx : x ∈ subtourLP n) (hq : q.Full)
    (L : q.SingleLink H T J U W) (hd : 2 ≤ (H \ q.trialEdges T J).card) (hV : V ∈ J ∩ q.ordinary) :
    testMass x V (D.tests V) + (if V = U then q.loss V + q.extra V else 0) ≤
      D.testCharge G V + q.loss V + q.extra V - D.bypassShare G M V := by
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hV).2)
  by_cases he : V = U
  · subst V
    have hh := D.free_tests L hd
    have ht : 0 ≤ D.testCharge G U :=
      add_nonneg (D.weight_nn G U) (mul_nonneg Incidence.paperPolicy.nonneg
        (ite_nonneg le_rfl (ite_nonneg (by norm_num) le_rfl)))
    have hb := D.bypass_le G M U
    rw [hh,sum_empty] at hb
    rw [testMass,hh,sum_empty,ite_eq_left rfl]
    linarith only [ht,hb]
  have hh := D.increment_capacity L.triad.rel.1 hV
  have hs : D.testSlot V ≤ 1 := by rw [testSlot];split <;> norm_num
  have hu : 0 ≤ ∑ Y ∈ D.untested V, surcharge x Y := sum_nonneg fun _ _ => surcharge_nn _
  rw [ite_eq_right he]
  linarith only [D.test_debit G M hx hq L.triad.rel.1 hV,hh,hu,mul_le_mul_of_nonneg_right hs hn]

end HeavyDirections

theorem OrientedBlock.two_tested (b : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (L : q.SingleLink H T J U W)
    (hd : 2 ≤ (H \ q.trialEdges T J).card) (hs : b.dirs.Saturated) :
    (∑ e ∈ H, (1-q.cap e)) + q.loss U + q.extra U ≤
      (b.bill G).shared + q.blockLosses J + q.overcharge J - (b.bill G).dPlus +
      (∑ e ∈ H \ q.trialEdges T J, (1-q.cap e)) := by
  have h := sum_le_sum (s:=J ∩ q.ordinary) fun V hV => b.dirs.debit_away G b.bypass hx hq L hd hV
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq',ite_eq_left (L.double hd).1,
    b.dirs.tested_loss L.keeps hs] at h
  rw [b.shared_total G hx L.triad.rel.1,blockLosses,overcharge,← sum_inter_add_sum_sdiff H
    (q.trialEdges T J)]
  simp only [OrientedBlock.bill,sum_sub_distrib]
  linarith only [h]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.two_tested
