import Reservations.PathTriadExceptional
import Reservations.PathBridgeFunding
import Reservations.PathTwoTerminal

/-!
# The unused premium when no string is skipped
On a heavy basis equal to the whole pool, the promotion charge is at
most the scalar premium times the covering deficit. The net comparison
can therefore use the actual deficits of the untested links.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
open Paths.Polygon.Problem (ρ)
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U W : Piece n}
  {S : q.PriceSeed} {B : q.BlockTrees} {H T : Labels q.final.card}

theorem OrientedBlock.simple_premium (b : q.OrientedBlock J H T) (G : Edges n)
    (Q : Paths.Search.Book q.F q.U) (l : Label q.final.card → Label n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hH : H ⊆ q.heavyPool J) :
    (∑ e ∈ H, Q.correction x e (l e)) + b.preSaving G Q l ≤
      ρ*(∑ e ∈ H, (1-q.cap e)) := by
  rw [OrientedBlock.preSaving,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun e he => ?_
  have h₁ := (mem_inter.mp (hH he)).1
  have hz := q.prescribed_bound hx hq e (mem_union_left _ h₁)
  have hb := (Q.average_range hx (mem_filter.mp h₁).1 hz).2
  have hd : max (1-Incidence.mass x q.U e) 0 =
      face x (b.dirs.owner e) (b.dirs.peer e) := by
    rw [face,← q.oriented_mass (b.dirs.actual e he)]
    rcases le_total 1 (Incidence.mass x q.U e) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  rw [Paths.Search.Book.correction,hd,OrientedBlock.priorGain,cap,q.oriented_mass (b.dirs.actual e he)]
  exact Paths.Search.Book.predecessor_algebra hb (face_nn ..) (b.weight_limit G hx he)

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem single_xp (hx : x ∈ subtourLP n) (hq : q.Full)
    (L : q.SingleLink (B.heavy J) (q.portion P.tree J) J U W) :
    Paths.Global.T * A.unused G J ≤ P.xp A G J := by
  have hj := L.triad.rel
  have hh := (A.blocks J hj.1).simple_premium G S.book P.labels hx hq L.base.sub
  have hs := skip_eq_cycles hj L.base
  rw [L.triad.single_count L.single,Nat.cast_zero] at hs
  have he : q.heavyPool J \ B.heavy J = ∅ := sdiff_eq_empty_iff_subset.mpr L.full_basis.ge
  rw [xp]
  rw [show Paths.Global.T = ρ/(Column.v:ℝ) by simp [Paths.Global.T,Paths.Price.T,ρ]]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ v_pos.le
  rw [RegionalDirections.premiumGap,he,sum_empty,RegionalDirections.priorAt,dite_eq_left hj.1,
    RegionalDirections.unused,hs,mul_zero,BlockTrees.prescribedLoss]
  linarith only [hh]

def baseBill (J : Finset (Piece n)) :=
  (A.blockBill G J).shared + q.blockLosses J + q.overcharge J - (A.blockBill G J).dPlus

theorem single_price (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (L : q.SingleLink (B.heavy J) (q.portion P.tree J) J U W) {δ : ℝ}
    (hd : B.prescribedLoss J ≤ P.baseBill A G J + δ) :
    P.remainingPrice A G J + B.completionCap J + ((Column.R:ℝ)-1) +
      (1+Paths.Global.T+qE)*q.hardLoss J ≤ (1+Paths.Global.T)*δ := by
  have g := L.triad
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hc := P.discount_count hs hj.1 hj.2.1
  rw [g.components L.base] at hc
  have h₀ := min_le_left (P.openCost A G J) (P.countCost A J)
  have he := skip_eq_cycles hj L.base
  rw [g.single_count L.single,Nat.cast_zero] at he
  conv_rhs at h₀ =>
    rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,rankCost,g.three,g.components L.base,
      g.one,g.unmarked L.single,show (P.discounted J).card = 0 by omega,he]
  simp only [show (3:ℕ)-2=1 by decide,Nat.cast_one,Nat.cast_zero,mul_zero,sum_empty] at h₀
  have hp := P.single_xp A G hx hq L
  rw [RegionalDirections.unused,TestBill.net,he,mul_zero] at hp
  rw [remainingPrice,blockNet,RegionalDirections.unused,TestBill.net,he,mul_zero]
  rw [baseBill] at hd
  linarith only [h₀,hp,mul_le_mul_of_nonneg_left hd tariff_values.2.1,
    B.refund_nn hb,q.pressureCredit_nn J,q.direct_nonneg hx hq hj.1]

theorem failed_pair_price (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (L : q.SingleLink (B.heavy J) (q.portion P.tree J) J U W)
    (hd : 2 ≤ P.failures J) {δ : ℝ}
    (hδ : (∑ e ∈ B.heavy J \ q.trialEdges (q.portion P.tree J) J, (1-q.cap e)) ≤
      q.loss U + q.extra U + δ) :
    P.remainingPrice A G J + B.completionCap J + ((Column.R:ℝ)-1) ≤
      (1+Paths.Global.T)*δ := by
  have hj := L.triad.rel
  have ht := (A.blocks J hj.1).two_tested G hx hq L hd (hsat J hj.1)
  have he : B.prescribedLoss J ≤ P.baseBill A G J + δ := by
    rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1,BlockTrees.prescribedLoss]
    linarith only [ht,hδ]
  linarith only [P.single_price A G hx hq hs L he,
    mul_nonneg (add_nonneg tariff_values.2.1 qe_nonneg) (q.hard_nn hx J)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.failed_pair_price
