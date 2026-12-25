import Reservations.PathNextSecondLedger
import Reservations.PathNextContacts

/-!
# §6.7. All unmarked blocks with exactly two isolates are paid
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

theorem two_leaves_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated)
    (g : q.TwoLeaves (B.heavy J) (q.portion P.tree J) J)
    (hm : (q.marked J).card = 0) (hc : B.completionCap J < 0.148) :
    P.localGap A G J ≤ 0 := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  have hd := P.discount_count hs hj g.rel.2.1
  rw [g.two] at hd
  have h₀ : ((P.discounted J).card:ℝ) ≤ 1 :=
    by exact_mod_cast (show (P.discounted J).card ≤ 1 by omega)
  have h₁ := mul_le_mul_of_nonneg_left h₀ tariff_values.1
  have h₂ : (A.blockBill G J).beyond ≤ (Column.f:ℝ)*8 := by
    rw [RegionalDirections.blockBill,dite_eq_left hj]
    have hh := (A.blocks J hj).not_tried hx hq hj (hsat J hj) G
    rw [g.missed,Nat.cast_ofNat] at hh
    exact (le_add_of_nonneg_right (mul_nonneg Incidence.paperPolicy.nonneg
      (Nat.cast_nonneg _))).trans hh
  have h₃ : B.prescribedLoss J ≤ (A.blockBill G J).shared + q.blockLosses J +
      q.overcharge J - (A.blockBill G J).dPlus + q.hardLoss J + 7*(Column.f:ℝ) := by
    rw [RegionalDirections.blockBill,dite_eq_left hj]
    exact g.ledger (A.blocks J hj) G hx hq (hsat J hj) hc
  have h₄ : 7*(Column.f:ℝ) + Paths.Global.T*((Column.f:ℝ)*8) + cs + 3 ≤
      (Column.R:ℝ)*4 := by
    norm_num [cs,Paths.Price.η,Paths.Global.T,Paths.Price.T,
      Column.R,Column.B,Column.f,Column.zeta,Column.mu,Column.rho,Column.v]
  have h₅ := P.blockNet_bound A G (J:=J)
  rw [B.active_net hj g.rel.2.1,g.two,g.iso,card_eq_zero.mp hm,sum_empty,rankCost,g.six,
    show (6:ℕ)-2 = 4 by decide,Nat.cast_ofNat,Nat.cast_ofNat] at h₅
  have h₆ := B.refund_nn hb
  rw [BlockTrees.refund] at h₆
  have hn : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  rw [localGap,ite_eq_left g.rel.2]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ MissBatch.rate_constants.2.2.2,h₃,h₄,h₅,h₆,hn,
    P.xp_nn A G hx hq hf hb,q.pressureCredit_nn J,q.bridgeCreditAt_nn hx hj,
    q.direct_nonneg hx hq hj,mul_nonneg qe_nonneg (q.hard_nn hx J)]

theorem two_isolates_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hm : (q.marked J).card = 0) (hi : (q.isolates J).card = 2) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  obtain ⟨g,hc⟩ := (P.contact_of_pos A G hx hq hs hf hsat hp hj h).two hm hi
  exact h.not_ge (P.two_leaves_paid A G hx hq hs hf hsat g hm hc)

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.two_isolates_paid
