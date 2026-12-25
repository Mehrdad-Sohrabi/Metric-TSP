import Reservations.PathTodayPolesSwap
import Reservations.PathTodayPolesCredit
import Reservations.PathTodayPolesCapacity
import Reservations.PathTodayProfiles

/-!
# §6.7. All active two-pole blocks with multiple isolates and strings
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z S : Piece n}
  {H T F : Labels q.final.card} {B : q.BlockTrees}

namespace PriceRun
variable {Seed : q.PriceSeed} (P : PriceRun Seed B) (A : RegionalDirections B P.tree) (G : Edges n)
theorem poles_refund (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : A.Saturated) (g : q.TwoPoles J)
    (hm : 2 ≤ (q.strings J).card) :
    q.hardLoss J + (A.blockBill G J).beyond + 2*(Column.f:ℝ)*q.skipSlots (B.heavy J) J ≤
      A.unused G J + B.refund J + (Column.f:ℝ)*((q.cycles J:ℝ)+2) := by
  have hj := g.rel
  let b := A.blocks J hj.1
  have hb := (mem_filter.mp hj.1).1
  have h := P.order.priority hx hq J hb
  have t := q.portion_forest A.tree hb
  have keeps := B.fixed_on A.extendsFixed hb
  obtain ⟨F,E,s⟩ := b.dirs.shift_exists hj h t keeps (hs J hj.1)
  have sw := b.dirs.poles_swap E g hm h t keeps s
  have hf := s.basis
  have locked : B.locked J ⊆ F :=
    inter_subset_right.trans (q.pinned_inside hj h s.preserve)
  have he := B.optimize.choose_spec.exchanged hb hf locked
  have hd := he.trans (b.dirs.poles_debit E G b.bypass hx hq g hm h t keeps
    (hs J hj.1) hf sw)
  have hu : 0 ≤ (b.bill G).beyond := sum_nonneg fun U _ =>
    b.dirs.beyond_nn b.group b.main U
  rw [RegionalDirections.unused,RegionalDirections.blockBill,dite_eq_left hj.1,
    BlockTrees.refund,TestBill.net]
  rw [← b.shared_total G hx hj.1] at hd
  change B.optimize.choose.prescribedLoss J ≤ (b.bill G).shared + q.blockLosses J +
    q.overcharge J - (b.bill G).dPlus + (Column.f:ℝ)*((q.cycles J:ℝ)+2) at hd
  dsimp only [b] at hd hu
  linarith only [hd,hu]

theorem poles_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : Seed.Ordinary)
    (hsat : A.Saturated) (g : q.TwoPoles J) (hm : 2 ≤ (q.strings J).card) :
    P.blockNet A G J + B.completionCap J + q.directBudget J + (1+qE)*q.hardLoss J ≤
      q.allMarks J - 0.160*((q.isolates J).card:ℝ) + 0.209*((q.cycles J:ℝ)+2) := by
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hh := P.order.priority hx hq J hb
  have hn := g.failed_bound hm hh (q.portion_forest A.tree hb) (B.fixed_on A.extendsFixed hb)
  have he : (((B.heavy J \ q.trialEdges (q.portion P.tree J) J).card:ℝ)) ≤ (q.cycles J:ℝ)+2 :=
    by exact_mod_cast hn
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  have h₀ : (A.blockBill G J).beyond ≤ (Column.f:ℝ)*((q.cycles J:ℝ)+2) := by
    rw [RegionalDirections.blockBill,dite_eq_left hj.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hf)
    refine le_trans (le_add_of_nonneg_right ?_)
      ((A.blocks J hj.1).not_tried hx hq hj.1 (hsat J hj.1) G)
    exact mul_nonneg hf (Nat.cast_nonneg _)
  have hT : 0 ≤ Paths.Global.T := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu]
  have hc := P.discount_count hs hj.1 hj.2.1
  rw [g.components hh.1] at hc
  have hprice := P.poles_refund A G hx hq hsat g hm
  have hb₀ := min_le_left (P.openCost A G J) (P.countCost A J)
  rw [blockNet]
  refine le_trans (add_le_add (add_le_add (add_le_add (sub_le_sub (sub_le_sub hb₀ le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) ?_
  rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,rankCost,g.size,g.components hh.1,
    show (P.discounted J).card = 0 by omega]
  simp only [Nat.add_sub_cancel,Nat.cast_one,Nat.cast_zero,mul_zero]
  unfold allMarks markValue
  have hz := mul_le_mul_of_nonneg_right missed_rates.1
    (show (0:ℝ) ≤ (q.cycles J:ℝ)+2 by positivity)
  unfold untestedRate at hz
  linarith only [hz,hprice,mul_le_mul_of_nonneg_left h₀ hT,
    mul_le_mul_of_nonneg_right missed_rates.2.1 (Nat.cast_nonneg (α:=ℝ) (q.isolates J).card)]

theorem poles_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : Seed.Ordinary)
    (hsat : A.Saturated) (g : q.TwoPoles J) (hm : 2 ≤ (q.strings J).card) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have hb := (mem_filter.mp g.rel.1).1
  have ht := P.poles_net A G hx hq hs hsat g hm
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
  have hv := linear_capped_marks (B:=B) hx hq g.rel
  have ht' : 0.428*residualMarks B J + 0.478 ≤
      0.377*(q.cycles J:ℝ) + 0.160*((q.isolates J).card:ℝ) + 0.063*((q.marked J).card:ℝ) := by
    unfold residualMarks endPenalty spare
    rw [g.components (B.basis J hb),g.size]
    push_cast
    obtain ⟨h₂,h₃⟩ := g.mark_capacity hm
    have h₄ := (card_le_card (q.mark_terminal_base J)).trans_eq g.size
    have h₅ := g.many
    have h₆ : ((q.marked J).card:ℝ) ≤ (q.isolates J).card + 2 := by exact_mod_cast h₄
    have h₇ : (2:ℝ) ≤ (q.isolates J).card := by exact_mod_cast h₅
    have h₈ : (0:ℝ) ≤ (q.marked J).card := Nat.cast_nonneg _
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) le_rfl) ?_
    rcases le_total (2+((q.marked J).card:ℝ)-((q.isolates J).card+2)) 0 with h|h
    · rw [max_eq_left h]
      linarith only [hz,h₇,h₈]
    rw [max_eq_right h]
    rcases (by omega : (q.isolates J).card = 2 ∨ (q.isolates J).card = 3 ∨
        4 ≤ (q.isolates J).card) with e|e|e
    · have h' : ((q.marked J).card:ℝ) ≤ 2 := by exact_mod_cast h₂ e
      linarith only [hz,h₇,h']
    · have h' : ((q.marked J).card:ℝ) ≤ 4 := by exact_mod_cast h₃ e
      have e' : ((q.isolates J).card:ℝ) = 3 := by exact_mod_cast e
      linarith only [hz,e',h']
    have e' : (4:ℝ) ≤ (q.isolates J).card := by exact_mod_cast e
    linarith only [hz,e',h₆]
  linarith only [ht,hc,hm',hd,hr,hv,ht',q.hard_nn hx J]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.poles_paid
