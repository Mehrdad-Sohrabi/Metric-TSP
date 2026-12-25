import Reservations.PathAdvanceTurnCover

/-!
# A second bill for the same singles

The reverse center losses are paid at most twice, open interval losses
at most four times, and pole deficits at most twice. All far endpoints
use a single bridge account. This estimate will have weight one fifth.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}
namespace MissBatch.Intervals
open Paths.Price (eps)
variable {M : q.MissBatch H T J} (A : M.Intervals)

theorem turn_loss (hx : x ∈ subtourLP n) :
    (∑ U ∈ A.reversals, q.loss (A.atTip U)) ≤ 2*q.hardLoss J := by
  have maps : ∀ U ∈ A.reversals, A.atTip U ∈ J ∩ q.ordinary :=
    fun _ hu => (A.revArrow hu).owner
  rw [q.hard_eq M.path.g.rel,blockLosses,mul_sum,← sum_fiberwise_of_maps_to
    (g:=A.atTip) maps (fun U => q.loss (A.atTip U))]
  refine sum_le_sum fun L hl => ?_
  have eq (V) (hv : V ∈ A.reversals.filter fun U => A.atTip U = L) :
      q.loss (A.atTip V) = q.loss L := congrArg _ (mem_filter.mp hv).2
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.tip_degree hl)
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp hl).2))

theorem pole_sum (hx : x ∈ subtourLP n) (hq : q.Full) (hd : ∀ V ∈ M.singles, ∃ U ∈ J ∩ q.ordinary, V ≠ U) :
    (∑ V ∈ A.poleTurns, M.rate V) ≤
    (∑ V ∈ A.poleTurns, (((Column.R:ℝ)-1)+M.singleFees (A.atTip V))) +
      (Paths.Price.bp:ℝ)*(2*q.cutDeficit J) := by
  have h := sum_le_sum (s:=A.poleTurns) fun _ hv => A.pole_rate hx hq hd hv
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have c : (A.poleTurns.card:ℝ) ≤ 2 := by exact_mod_cast A.pole_turns_le
  have pos := mul_nonneg betaFacts.2.1 (q.cutDeficit_nn (mem_filter.mp M.path.g.rel.1).1)
  linarith only [h,mul_le_mul_of_nonneg_right c pos]

namespace TurnIntervals
variable {A} (B : A.TurnIntervals)

theorem spread (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ A.reversals) :
    M.rate U ≤ ((Column.R:ℝ)-1) +
      (Paths.Price.bp:ℝ)*(q.loss (A.atTip U) + ∑ V ∈ B.inside U, q.loss V) +
      B.cost U + M.singleFees (A.atTip U) := by
  have a := A.revArrow hu
  have us := (mem_filter.mp hu).1
  have h₁ := a.face_bound (B.segment U hu) (B.outside U hu) hx
  have hl : 0 ≤ q.loss (A.atTip U) + ∑ V ∈ B.inside U, q.loss V :=
    add_nonneg (q.loss_nn hx (q.ordinary_final (mem_inter.mp a.owner).2))
      (sum_nonneg fun _ h => q.loss_nn hx
        (q.ordinary_final (mem_inter.mp ((B.segment U hu).inside h)).2))
  have h₂ : 0 ≤ B.cost U := le_min betaFacts.1
    (mul_nonneg (by norm_num [Paths.Price.eps,Column.f]) (le_max_left _ _))
  have h₃ := M.singleFees_le hx (A.atTip U)
  have h₄ := M.single_cap hx hq us
  rcases le_total (eps:ℝ) ((Paths.Price.bp:ℝ)*q.isolateMass J (A.atTip U)) with h|h
  · rw [min_eq_left h] at h₃
    obtain ⟨_,hb,_,_,_,_,he,_⟩ := betaFacts
    rw [rate]
    linarith only [h₂,h₃,he,mul_nonneg hb hl,mul_le_mul_of_nonneg_left h₄ tariff_values.2.1]
  rw [min_eq_right h] at h₃
  have hp := A.tip_face hx us
  rw [face,pairSum_comm] at hp
  have h₅ : M.rate U ≤ ((Column.R:ℝ)-1) + (Paths.Price.bp:ℝ)*
      ((q.loss (A.atTip U) + ∑ V ∈ B.inside U, q.loss V)+q.isolateMass J (A.atTip U)) +
      B.cost U := by
    unfold rate cost tipDebit
    refine scaled (add_nonneg hl (isolateMass_nn hx)) h₄ ?_
    exact hp.trans h₁
  linarith only [h₃,h₅]

include B in
theorem ordinary_sum (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ V ∈ A.reversals, M.rate V) ≤
    (∑ V ∈ A.reversals, (((Column.R:ℝ)-1)+M.singleFees (A.atTip V))) +
      (Paths.Price.bp:ℝ)*(2*q.hardLoss J + 4*M.freeLoss) + q.bridgeCreditAt J := by
  have h := sum_le_sum (s:=A.reversals) fun _ hv => B.spread hx hq hv
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,sum_add_distrib] at h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left (add_le_add (A.turn_loss hx) (B.coverage hx))
    betaFacts.2.1
  linarith only [h,hh,B.far_total hx]

end TurnIntervals

theorem reverse_bill (hx : x ∈ subtourLP n) (hq : q.Full) (hd : ∀ V ∈ M.singles, ∃ U ∈ J ∩ q.ordinary, V ≠ U) :
    (∑ V ∈ M.singles, M.rate V) ≤
      (M.singles.card:ℝ)*((Column.R:ℝ)-1) +
      (Paths.Price.bp:ℝ)*(2*q.hardLoss J + 4*M.freeLoss + 2*q.cutDeficit J) +
      q.bridgeCreditAt J + ∑ V ∈ M.singles, M.singleFees (A.atTip V) := by
  obtain ⟨B⟩ := A.has_turns
  have sub : A.reversals ⊆ M.singles := filter_subset _ _
  have h := add_le_add (A.pole_sum hx hq hd) (B.ordinary_sum hx hq)
  rw [poleTurns,sum_sdiff sub] at h
  have join := sum_sdiff sub (f:=fun V => ((Column.R:ℝ)-1)+M.singleFees (A.atTip V))
  conv_rhs at join => rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [h,join]

end MissBatch.Intervals
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.reverse_bill
