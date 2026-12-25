import Reservations.PathNextTogether

/-!
# §6.7. Two arbitrary failed prescriptions on a single string

Separate the case of two different owners and the case of one owner.
In the latter case even the full flat tariff fits the two available
isolate allowances together with the completion.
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

variable {f : Label q.final.card} {B : q.BlockTrees}
namespace ArrowMiss
variable (a : q.ArrowMiss H T J e U X) (b : q.ArrowMiss H T J f U Y)
include a b

theorem joint_test (D : q.HeavyDirections J H T) (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hef : e ≠ f) (hv : V ∈ J ∩ q.ordinary) :
    testMass x V (D.tests V) + (if V = U then surcharge x X+surcharge x Y else 0) ≤
      D.testCharge G V + q.loss V + q.extra V - D.bypassShare G M V := by
  by_cases he : V = U
  · subst V
    have hj := a.b.g.rel.1
    have h : D.tests U = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun Z hz => ?_
      have hu := D.held_sub U (mem_inter.mp hz).1
      rw [a.full_pair b hef,mem_insert,mem_singleton] at hu
      exact hu.elim (fun w => a.absent D (w ▸ hz)) (fun w => b.absent D (w ▸ hz))
    have ht := D.test_debit G M hx hq hj hv
    rw [h,sum_empty] at ht
    have hs := q.extra_le hj (mem_inter.mp hv).1 (mem_inter.mp hv).2
    rw [a.full_pair b hef,sum_pair (a.different b hef)] at hs
    rw [h,ite_eq_left rfl]
    have h₀ := q.loss_nn hx (q.ordinary_final (mem_inter.mp hv).2)
    have he' : D.testSlot U ≤ 1 := by rw [HeavyDirections.testSlot];split <;> norm_num
    linarith only [ht,hs,mul_le_mul_of_nonneg_right he' h₀]
  have h := a.one_site D G M hx hq hv
  rw [ite_eq_right he] at h ⊢; assumption

theorem joint_bill (D : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.dirs.Saturated)
    (h : (H \ q.trialEdges T J).card = 2) (hef : e ≠ f) :
    (∑ e ∈ H, (1-q.cap e)) ≤ (D.bill G).shared + q.blockLosses J + q.overcharge J -
      (D.bill G).dPlus + ((face x U X - surcharge x X) + (face x U Y - surcharge x Y)) := by
  have hh := sum_le_sum (s:=J ∩ q.ordinary) fun _ hv => a.joint_test b D.dirs G D.bypass hx hq hef hv
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left a.owner,D.dirs.tested_loss a.b.keeps hs,
    sum_sub_distrib (s:=J ∩ q.ordinary),sum_add_distrib,sum_add_distrib] at hh
  rw [D.shared_total G hx a.b.g.rel.1,blockLosses,overcharge,
    ← sum_inter_add_sum_sdiff H (q.trialEdges T J),a.missed b h hef]
  simp only [OrientedBlock.bill]
  linarith only [hh]

theorem joint_allocated (hx : x ∈ subtourLP n) (hq : q.Full)
    (hc : B.completionCap J < 1) (hef : e ≠ f) :
    (face x U X-surcharge x X)+(face x U Y-surcharge x Y)+
      Paths.Global.T*((Column.f:ℝ)*2) ≤
      2*((Column.R:ℝ)-1) + B.completionCap J + q.hardLoss J + q.bridgeCreditAt J := by
  have hu : q.isolateMass J U ≤ B.completionCap J :=
    isolate_star_covered hx a.b.g.rel.1 a.owner hc
  have hl : q.loss U ≤ q.hardLoss J := by
    rw [q.hard_eq a.b.g.rel,blockLosses]
    exact single_le_sum (f:=q.loss) (fun _ h =>
      q.loss_nn hx (q.ordinary_final (mem_inter.mp h).2)) a.owner
  have ht : (Column.f:ℝ) + Paths.Global.T*((Column.f:ℝ)*2) ≤ 2*((Column.R:ℝ)-1) :=
    by norm_num [Paths.Global.T,Paths.Price.T,Column.R,Column.B,Column.f,Column.v,
      Column.zeta,Column.mu,Column.rho]
  have hm : max (Column.f:ℝ) (q.isolateMass J U) ≤ Column.f + B.completionCap J :=
    max_le (le_add_of_nonneg_right ((isolateMass_nn hx).trans hu))
      (hu.trans (le_add_of_nonneg_left Incidence.paperPolicy.nonneg))
  linarith only [a.joint_faces b hx hq hef,hm,ht,hl,q.bridgeCreditAt_nn hx a.b.g.rel.1]

end ArrowMiss
namespace Straight
variable (g : q.Straight H T J)
include g

theorem pair_price (D : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.dirs.Saturated)
    (h : (H \ q.trialEdges T J).card = 2) (hc : B.completionCap J < 1) :
    (∑ e ∈ H, (1-q.cap e)) + Paths.Global.T*((Column.f:ℝ)*2) ≤
      (D.bill G).shared + q.blockLosses J + q.overcharge J - (D.bill G).dPlus +
      2*((Column.R:ℝ)-1) + B.completionCap J + q.hardLoss J + q.bridgeCreditAt J := by
  obtain ⟨e,f,hef,heq⟩ := card_eq_two.mp h
  obtain ⟨U,X,a⟩ := g.arrow (show e ∈ H \ q.trialEdges T J by rw [heq];simp)
  obtain ⟨V,Y,b⟩ := g.arrow (show f ∈ H \ q.trialEdges T J by rw [heq];simp)
  by_cases hn : U = V
  · subst V
    linarith only [a.joint_bill b D G hx hq hs h hef,a.joint_allocated b hx hq hc hef]
  linarith only [a.prescribed b D G hx hq hs h hn hef,a.two_arrows b hx hq hc hn]

end Straight
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Straight.pair_price
