import Reservations.PathTriadMarks
import Reservations.PathTriadRefund

/-!
# Paying every three-terminal isolate block with at least two strings
The two-pole pressure uses only two supplements. The matching covering
basis releases all second incidences, including on the skipped strings.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem Triad.credit (g : q.Triad J) (hx : x ∈ subtourLP n) (hm : 2 ≤ (q.strings J).card) :
    0.586*(q.cycles J:ℝ) - 0.587*q.hardLoss J - 0.060 ≤ q.pressureCredit J := by
  have hw : 0.586 ≤ 2*wi ∧ 2*wi ≤ 0.587 := by
    norm_num [wi,Paths.Price.wi,Column.k,Column.f,Column.sig]
  have hf := q.weight_le_credit J dense_rates.1 le_rfl
  rw [max_eq_left (sub_nonneg.mpr weight_limits.2.1),endFee,← mul_assoc] at hf
  have hp := mul_le_mul_of_nonneg_left (triad_pressure hx g hm) dense_rates.1
  have hh := end_count g.rel.1
  rw [g.three,g.one,Nat.cast_ofNat,Nat.cast_one] at hh
  linarith only [hf,hp,hh,
    mul_le_mul_of_nonneg_right hw.1 (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
    mul_le_mul_of_nonneg_right hw.2 (q.hard_nn hx J),
    mul_le_mul_of_nonneg_right dense_rates.2.2.2.2.2.2
      (Nat.cast_nonneg (α:=ℝ) (q.activeEnds J).card)]

theorem PriceRun.triad_paid (P : PriceRun S B) (A : RegionalDirections B P.tree)
    (G : Edges n) (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (g : q.Triad J) (hm : 2 ≤ (q.strings J).card) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have ht := P.triad_net A G hx hq hs hsat g hm
  have hc := g.credit hx hm
  have hz : (1:ℝ) ≤ q.cycles J := by
    have := g.rank
    exact_mod_cast (show 1 ≤ q.cycles J by omega)
  have hm' := (mark_cost_le hx hq g.rel.1).trans
    (mul_le_mul_of_nonneg_right tariff_values.2.2.2.1 (Nat.cast_nonneg _))
  have hd := q.direct_nonneg hx hq g.rel.1
  have hf : 0.13 ≤ qE := by
    norm_num [qE,Paths.Price.qE,Paths.Price.τ,Column.cQ,Column.zeta,Column.mu,Column.rho,
      Column.v,Column.B,Column.h,Column.fH,Column.theta,Column.R,Column.f]
  have hr := mul_le_mul_of_nonneg_right hf (q.hard_nn hx J)
  have h₀ : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  have hh := (card_le_card g.marked_sub).trans_eq g.two
  rcases (by omega : (q.marked J).card = 0 ∨ (q.marked J).card = 1 ∨
      (q.marked J).card = 2) with h|h|h
  · rw [h,Nat.cast_zero] at hm'
    linarith only [ht,hc,hz,hm',hd,hr,h₀,q.hard_nn hx J]
  · rw [h,Nat.cast_one] at hm'
    linarith only [ht,hc,hz,hm',hd,hr,g.completion_mark hx hq B h.ge,q.hard_nn hx J]
  rw [h,Nat.cast_ofNat] at hm'
  linarith only [ht,hc,hz,hm',hd,hr,g.completion_mark hx hq B (by omega),
    g.both_marks hx hq hm h]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.triad_paid
