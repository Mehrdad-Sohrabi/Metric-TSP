import Reservations.PathNextPair

/-!
# §6.7. Two necessary price inequalities for an unmarked counterexample

The first comparison retains the maximum capped completion. The second
retains the actual primary loss and a single flat tariff per failed edge.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem uncovered_cost (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hr : q.relevant J)
    (h : 0 < P.localGap A G J) (hm : (q.marked J).card = 0) :
    B.completionCap J + 0.160*((q.isolates J).card:ℝ) + 1.160*(q.spare (B.heavy J) J:ℝ)
      + 1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      qE*q.hardLoss J + (q.hardLoss J-P.secondUse A J) < 0.209*(P.failures J:ℝ) := by
  have hb := (mem_filter.mp hr.1).1
  have hg : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left hr.1]
    exact Nat.cast_nonneg _
  have hd := P.net_failures A G hx hq hs hsat hr
  rw [hm,Nat.cast_zero] at hd
  rw [localGap,ite_eq_left hr.2] at h
  linarith only [h,P.xp_nn A G hx hq hf hb,q.pressureCredit_nn J,q.bridgeCreditAt_nn hx hr.1,
    hd,hg,B.refund_nn hb,q.direct_nonneg hx hq hr.1]

theorem positive_straight (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (g : q.TwoPoles J)
    (h : 0 < P.localGap A G J) (hm : (q.marked J).card = 0) :
    (A.blockBill G J).shared + q.blockLosses J + q.overcharge J - (A.blockBill G J).dPlus +
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) +
      B.completionCap J + q.hardLoss J + q.bridgeCreditAt J <
    B.prescribedLoss J + Paths.Global.T*((Column.f:ℝ)*(P.failures J:ℝ)) := by
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hclass := g.components (B.basis J hb)
  have hdisc := P.discount_count hs hj.1 hj.2.1
  have hd : (P.discounted J).card = 0 := by omega
  have hbnd : (A.blockBill G J).beyond ≤ (Column.f:ℝ)*(P.failures J:ℝ) := by
    rw [RegionalDirections.blockBill,dite_eq_left hj.1,failures]
    exact (le_add_of_nonneg_right (mul_nonneg Incidence.paperPolicy.nonneg
      (Nat.cast_nonneg _))).trans ((A.blocks J hj.1).not_tried hx hq hj.1 (hsat J hj.1) G)
  have hT : 0 ≤ Paths.Global.T := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu]
  have hv := P.blockNet_bound A G (J:=J)
  rw [B.active_net hj.1 hj.2.1,rankCost,g.size,Nat.add_sub_cancel,hclass,card_eq_zero.mp hm,hd] at hv
  simp only [Nat.cast_one,Nat.cast_zero,mul_zero,sum_empty] at hv
  have h₃ := B.refund_nn hb
  rw [BlockTrees.refund] at h₃
  rw [localGap,ite_eq_left hj.2] at h
  linarith only [h,P.xp_nn A G hx hq hf hb,q.pressureCredit_nn J,
    hv,h₃,q.direct_nonneg hx hq hj.1,mul_nonneg qe_nonneg (q.hard_nn hx J),
    mul_le_mul_of_nonneg_left hbnd hT]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.uncovered_cost
#print axioms Reservations.Bands.Region.Schedule.PriceRun.positive_straight
