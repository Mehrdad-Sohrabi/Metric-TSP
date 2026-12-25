import Reservations.PathTodaySole
import Reservations.PathNetMissed

/-!
# §6.7. A single ordinary vertex and unmarked terminals

The usual test count suffices for a completion of mass at least 0.1.
Below this threshold charge the two deficits together, using the
actual completion to bound all mass leaving the usable pair.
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

theorem sole_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary) (hsat : A.Saturated)
    (hj : q.relevant J) (ht : (q.terminals J).card = 4) (hi : (q.isolates J).card = 2)
    (hm : (q.marked J).card = 0) (hz : q.cycles J = 0)
    (h₁ : (q.strings J).card = 1) (h₂ : (J ∩ q.ordinary).card = 1)
    (hf : P.failures J = 2) :
    P.blockNet A G J ≤ 0 := by
  have hb := (mem_filter.mp hj.1).1
  have h := B.basis J hb
  have hk := B.fixed_on A.extendsFixed hb
  have g : q.TwoPoles J := ⟨hj,by omega,hi.ge⟩
  have hclass := g.components h
  have hdisc := P.discount_count hs hj.1 hj.2.1
  have hd : (P.discounted J).card = 0 := by omega
  have he := q.pool_count hj
  have hz' := q.cycles_eq hj h
  have ho : (B.heavy J).card = 2 := by omega
  have hfail : B.heavy J \ q.trialEdges (q.portion P.tree J) J = B.heavy J :=
    eq_of_subset_of_card_le sdiff_subset (ho.le.trans hf.ge)
  have hbnd : (A.blockBill G J).beyond ≤ (Column.f:ℝ)*2 := by
    have h₀ := (A.blocks J hj.1).not_tried hx hq hj.1 (hsat J hj.1) G
    rw [hfail,ho,Nat.cast_ofNat] at h₀
    rw [RegionalDirections.blockBill,dite_eq_left hj.1]
    exact (le_add_of_nonneg_right (mul_nonneg Incidence.paperPolicy.nonneg
      (Nat.cast_nonneg _))).trans h₀
  have hT : 0 ≤ Paths.Global.T ∧ Paths.Global.T*((Column.f:ℝ)*2) ≤ 0.085 ∧
      (1+Paths.Global.T)*((Column.f:ℝ)*2) ≤ 0.418 := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu,Column.f]
  have hr : 1-(Column.R:ℝ) ≤ -0.160 := missed_rates.2.1
  have hc₀ : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  have ha := q.direct_nonneg hx hq hj.1
  have hn := q.hard_nn hx J
  have hq' := mul_nonneg qe_nonneg hn
  rcases le_or_gt 0.1 (B.completionCap J) with hc|hc
  · have hs' : q.skipSlots (B.heavy J) J = 0 := by
      rw [skipSlots,ite_eq_left (show 2 ≤ (q.terminals J).card from by omega)]
      have he' := q.skipped_eq_omitted hj.1 h
      rw [poolOmitted,card_sdiff_of_subset h.sub] at he'
      rw [show (q.skippedStrings (B.heavy J) J).card = 0 by omega,Nat.cast_zero]
    have h₀ := min_le_left (P.openCost A G J) (P.countCost A J)
    conv_rhs at h₀ =>
      rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,rankCost,ht,hclass,hi,
        card_eq_zero.mp hm,hd,hs']
    simp only [show (4:ℕ)-2=2 by decide,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,
      mul_zero,sum_empty] at h₀
    rw [blockNet]
    linarith only [hc,h₀,hr,ha,hq',hT.2.2,A.unused_nn G hx hq hj.1,B.refund_nn hb,
      mul_le_mul_of_nonneg_left hbnd tariff_values.2.1]
  obtain ⟨U,hu⟩ := card_eq_one.mp h₂
  have h₀ : B.prescribedLoss J ≤ (A.blockBill G J).shared + q.blockLosses J + q.overcharge J -
      (A.blockBill G J).dPlus + 0.2 := by
    rw [RegionalDirections.blockBill,dite_eq_left hj.1]
    exact (A.blocks J hj.1).sole_bill G hx hq hj.1 hu hi hc hk hfail
  have hv := P.blockNet_bound A G (J:=J)
  rw [B.active_net hj.1 hj.2.1,rankCost,ht,hclass,hi,card_eq_zero.mp hm,hd] at hv
  simp only [show (4:ℕ)-2=2 by decide,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,
    mul_zero,sum_empty] at hv
  have h₃ := B.refund_nn hb
  rw [BlockTrees.refund] at h₃
  linarith only [h₀,hv,h₃,hr,ha,hc₀,hq',hn,hT.2.1,
    mul_le_mul_of_nonneg_left hbnd hT.1]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.sole_net
