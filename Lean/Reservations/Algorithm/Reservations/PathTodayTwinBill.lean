import Reservations.PathTodayTwinAllocation

/-!
# §6.7. Accounting for the two failed links

The two missing links have distinct owners. Their terminal surcharges
are absent in the tested part of the bill. Both may therefore be
subtracted from the sum of their actual capped deficits.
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


namespace TwinEnd
variable (a : q.TwinEnd H T J U X)
include a
theorem absent (D : q.HeavyDirections J H T) : X ∉ D.tests U := by
  intro h
  obtain ⟨h,hc⟩ := mem_inter.mp h
  obtain ⟨e,he,hu,hx⟩ := D.held_mem.mp h
  rw [← hu,← hx] at hc
  have eq : Sym2.map q.U e = s(U,X) := by
    rw [D.actual e he,hu,hx]
  exact a.failed he eq (D.tested_edge a.b.keeps he hc)

theorem one_site (D : q.HeavyDirections J H T) (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hv : V ∈ J ∩ q.ordinary) :
    testMass x V (D.tests V) + (if V = U then surcharge x X else 0) ≤
      D.testCharge G V + q.loss V + q.extra V - D.bypassShare G M V := by
  have hj := a.b.g.rel.1
  have hc : (∑ Z ∈ D.tests V, surcharge x Z) +
      (if V = U then surcharge x X else 0) ≤ q.extra V := by
    have hh := q.extra_le hj (mem_inter.mp hv).1 (mem_inter.mp hv).2
    have hs : D.tests V ⊆ usable R.graph J V := inter_subset_left.trans (D.held_sub _)
    by_cases he : V = U
    · subst V
      rw [ite_eq_left rfl,add_comm,← sum_insert (a.absent D)]
      exact (sum_le_sum_of_subset_of_nonneg (insert_subset a.usable_link hs)
        (fun _ _ _ => surcharge_nn _)).trans hh
    rw [ite_eq_right he,add_zero]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => surcharge_nn _)).trans hh
  have h₀ := q.loss_nn hx (q.ordinary_final (mem_inter.mp hv).2)
  have hs : D.testSlot V ≤ 1 := by rw [HeavyDirections.testSlot];split <;> norm_num
  linarith only [hc,D.test_debit G M hx hq hj hv,mul_le_mul_of_nonneg_right hs h₀]


variable (b : q.TwinEnd H T J V Y)
include b

theorem missed (h : (H \ q.trialEdges T J).card = 2) (hne : U ≠ V) :
    (∑ e ∈ H \ q.trialEdges T J, (1-q.cap e)) = face x U X + face x V Y := by
  obtain ⟨e,he,eh⟩ := a.edge
  obtain ⟨f,hf,fh⟩ := b.edge
  have hd : e ≠ f := by
    rintro rfl
    rw [eh] at fh
    rcases Sym2.eq_iff.mp fh with hh|hh
    · exact hne hh.1
    exact (mem_sdiff.mp b.terminal).2 (hh.1 ▸ (mem_inter.mp a.owner).2)
  have heq : ({e,f} : Finset _) = H \ q.trialEdges T J := by
    refine eq_of_subset_of_card_le (insert_subset he (singleton_subset_iff.mpr hf)) ?_
    rw [card_pair hd,h]
  rw [← heq,sum_pair hd,cap,cap,q.oriented_mass eh,q.oriented_mass fh]
  rfl

theorem prescribed (B : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : B.dirs.Saturated)
    (h : (H \ q.trialEdges T J).card = 2) (hne : U ≠ V) :
    (∑ e ∈ H, (1-q.cap e)) ≤ (B.bill G).shared + q.blockLosses J + q.overcharge J -
      (B.bill G).dPlus + ((face x U X - surcharge x X) + (face x V Y - surcharge x Y)) := by
  have step (W) (hw : W ∈ J ∩ q.ordinary) :
      testMass x W (B.dirs.tests W) + (if W = U then surcharge x X else 0) +
      (if W = V then surcharge x Y else 0) ≤ B.dirs.testCharge G W + q.loss W +
        q.extra W - B.dirs.bypassShare G B.bypass W := by
    by_cases he : W = V
    · subst W
      rw [ite_eq_right hne.symm,add_zero]
      exact b.one_site B.dirs G B.bypass hx hq hw
    rw [ite_eq_right he,add_zero]
    exact a.one_site B.dirs G B.bypass hx hq hw
  have hh := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left a.owner,
    sum_ite_eq',ite_eq_left b.owner,B.dirs.tested_loss a.b.keeps hs,
    sum_sub_distrib (s:=J ∩ q.ordinary),sum_add_distrib,sum_add_distrib] at hh
  rw [B.shared_total G hx a.b.g.rel.1,blockLosses,overcharge,
    ← sum_inter_add_sum_sdiff H (q.trialEdges T J),a.missed b h hne]
  simp only [OrientedBlock.bill]
  linarith only [hh]

end TwinEnd
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwinEnd.prescribed
