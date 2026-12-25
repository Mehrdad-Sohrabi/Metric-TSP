import Reservations.PathNextSecondCost

/-!
# §6.7. The eight actual failures require only seven failure payments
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

namespace TwoLeaves
variable (g : q.TwoLeaves H T J)
include g

variable {B : q.BlockTrees}

theorem site (D : q.HeavyDirections J H T) (G : Edges n) (K : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ J ∩ q.ordinary)
    (hv : V ∈ J ∩ q.ordinary) (hw : W ∈ q.isolates J)
    (ha : (q.indexed T).Adj V W) (hl : Residual.LeafAt (q.indexed T) J W V)
    (hc : B.completionCap J < 0.148) :
    testMass x U (D.tests U) + (∑ e ∈ q.flags H T U, (1-q.cap e)) +
      (if U = V then (Column.f:ℝ) else 0) ≤ D.testCharge G U +
      2*q.loss U + q.extra U - D.bypassShare G K U + (Column.f:ℝ)*((q.flags H T U).card:ℝ) := by
  have ht := D.test_debit G K hx hq g.rel.1 hu
  by_cases h : q.valence H U < q.valence T U
  · have empty : D.tests U = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun X hx => ?_
      obtain ⟨hx,hv'⟩ := mem_inter.mp hx
      obtain ⟨e,he,eq,rfl⟩ := D.held_mem.mp hx
      have h₁ : e ∈ q.linksAt H U := mem_filter.mpr ⟨he,by rw [D.actual e he,eq];simp⟩
      exact (mem_sdiff.mp (g.not_tried hu h h₁)).2 (D.tested_edge g.keep he (by rwa [eq]))
    rw [HeavyDirections.testSlot,empty,sum_empty,ite_eq_right Finset.not_nonempty_empty] at ht
    rw [empty,(g.flagged hu h).1,show (q.linksAt H U).card = 2 from g.ordinary_two hu,Nat.cast_ofNat]
    linarith only [ht,g.pair_fee hx hq hu hv hw ha hl hc]
  have hn : U ≠ V := by
    intro e
    subst V
    exact q.isolate_no_heavy g.rel.1 g.hh.1 hw (contained_at g.keep (le_of_not_gt h) ha).symm
  have he : q.flags H T U = ∅ := ite_eq_right
    (fun hh => h (hh.2.resolve_left (not_not.mpr (mem_inter.mp hu).2)))
  rw [he,card_empty,Nat.cast_zero,mul_zero,sum_empty,ite_eq_right hn]
  have hs := D.increment_capacity g.rel.1 hu
  have h₁ : D.testSlot U ≤ 1 := by rw [HeavyDirections.testSlot];split <;> norm_num
  have h₂ : 0 ≤ ∑ Y ∈ D.untested U, surcharge x Y := sum_nonneg fun _ _ => surcharge_nn _
  have h₃ := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  linarith only [ht,h₂,h₃,hs,mul_le_mul_of_nonneg_right h₁ h₃]

theorem ledger (D : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.dirs.Saturated)
    (hc : B.completionCap J < 0.148) :
    (∑ e ∈ H, (1-q.cap e)) ≤
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      q.hardLoss J + 7*(Column.f:ℝ) := by
  obtain ⟨W,hw⟩ := card_pos.mp (show 0 < (q.isolates J).card by rw [g.iso]; decide)
  obtain ⟨V,hv,ha,hl⟩ := g.leaf_at hw
  have h := sum_le_sum (s:=J ∩ q.ordinary) fun _ hu =>
    g.site D.dirs G D.bypass hx hq hu hv hw ha hl hc
  have h₁ : (∑ U ∈ J ∩ q.ordinary, ∑ e ∈ q.flags H T U, (1-q.cap e)) =
      ∑ e ∈ H \ q.trialEdges T J, (1-q.cap e) := by
    rw [g.ordinary_cover,sum_biUnion g.flags_disjoint]
  have h₂ : (∑ U ∈ J ∩ q.ordinary, ((q.flags H T U).card:ℝ)) = 8 := by
    have h₀ := g.missed
    rw [g.ordinary_cover,card_biUnion g.flags_disjoint] at h₀
    exact_mod_cast h₀
  rw [sum_add_distrib,sum_add_distrib,D.dirs.tested_loss g.keep hs,h₁,
    sum_inter_add_sum_sdiff,sum_ite_eq' _ V,ite_eq_left hv,
    sum_add_distrib,sum_sub_distrib (s:=J ∩ q.ordinary),sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,h₂] at h
  rw [D.shared_total G hx g.rel.1,q.hard_eq g.rel,blockLosses,overcharge]
  simp only [OrientedBlock.bill]
  linarith only [h]

end TwoLeaves
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoLeaves.ledger
