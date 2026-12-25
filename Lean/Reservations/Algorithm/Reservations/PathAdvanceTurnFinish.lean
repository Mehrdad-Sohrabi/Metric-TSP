import Reservations.PathAdvanceTurnSpread
import Reservations.PathAdvanceTurnStar

/-!
# The single-string estimate for unmarked blocks

The forward cost is weighted by four fifths and the reverse cost by
one fifth. A single budget for bridge credit and a single completing
forest suffice for the combination.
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
variable {M : q.MissBatch H T J} (A : M.Intervals)

theorem turn_allowances :
    0.4*(Paths.Price.bp:ℝ) ≤ qE ∧
    0.8+0.8*(Paths.Price.bp:ℝ) ≤ 1+Paths.Global.T ∧
    0.4*(Paths.Price.bp:ℝ) ≤ 1 := by
  norm_num [qE,Paths.Price.qE,Paths.Price.τ,Paths.Price.bp,Paths.Price.eps,
    Paths.Global.T,Paths.Price.T,Column.cQ,Column.B,Column.h,Column.theta,
    Column.fH,Column.R,Column.f,Column.v,Column.zeta,Column.mu,Column.rho]

theorem turned_total :
    (∑ W ∈ q.isolates J, A.turned W) =
      0.8*(∑ V ∈ M.singles, M.singleFees V) +
      0.2*(∑ V ∈ M.singles, M.singleFees (A.atTip V)) := by
  simp only [turned]
  rw [sum_comm]
  simp only [portion,sum_add_distrib,← mul_sum,singleFees]

theorem turned_bill (hx : x ∈ subtourLP n) (hq : q.Full) (hd : ∀ V ∈ M.singles, ∃ U ∈ J ∩ q.ordinary, V ≠ U) :
    (∑ V ∈ M.singles, M.rate V) ≤
      (M.singles.card:ℝ)*((Column.R:ℝ)-1) + qE*q.hardLoss J +
      (1+Paths.Global.T)*M.freeLoss + q.cutDeficit J + q.bridgeCreditAt J +
      ∑ W ∈ q.isolates J, A.turned W := by
  obtain ⟨h₁,h₂,h₃⟩ := turn_allowances
  rw [A.turned_total]
  linarith only [M.single_bill hx hq,A.reverse_bill hx hq hd,
    mul_le_mul_of_nonneg_right h₁ (q.hard_nn hx J),
    mul_le_mul_of_nonneg_right h₂ (M.free_nn hx),
    mul_le_mul_of_nonneg_right h₃ (q.cutDeficit_nn (mem_filter.mp M.path.g.rel.1).1)]

theorem turn_budget (hx : x ∈ subtourLP n) (hq : q.Full) (hd : ∀ V ∈ M.singles, ∃ U ∈ J ∩ q.ordinary, V ≠ U) :
    (∑ U ∈ M.owners, M.rate U) ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + qE*q.hardLoss J +
      (1+Paths.Global.T)*M.freeLoss + q.cutDeficit J + q.bridgeCreditAt J +
      ∑ W ∈ q.isolates J, A.totalDue W := by
  have h := sum_le_sum (s:=M.doubles) fun _ hu => M.double_bill hx hq hu
  rw [sum_add_distrib,← sum_mul,sum_comm (s:=M.doubles) (t:=q.isolates J)] at h
  have h₀ : (∑ U ∈ M.doubles, ((q.stake H T J U).card:ℝ)) + (M.singles.card:ℝ)
      ≤ (q.isolates J).card := by exact_mod_cast M.charge_count
  have he := mul_le_mul_of_nonneg_right h₀ betaFacts.2.2.2.2.2.2.2.1
  rw [← sum_sdiff M.single_sub,← doubles]
  simp only [totalDue,sum_add_distrib]
  linarith only [h,A.turned_bill hx hq hd,he]

end MissBatch.Intervals

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

include M in
theorem straight_cut (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) :
    P.localGap A G J ≤ q.cutDeficit J := by
  rcases le_or_gt (P.localGap A G J) 0 with small|pos
  · exact small.trans (q.cutDeficit_nn (mem_filter.mp M.path.g.rel.1).1)
  obtain ⟨W,hw,need⟩ := P.unmet_charge A G M hx hq hs hsat pos hm
  obtain ⟨U,hu,_⟩ := M.unmet_pair hx hw need
  obtain ⟨C⟩ := M.has_intervals
  have hd : ∀ V ∈ M.singles, ∃ U ∈ J ∩ q.ordinary, V ≠ U := fun _ vs =>
    ⟨U,M.sub (M.double_sub hu),fun e => (mem_sdiff.mp hu).2 (e ▸ vs)⟩
  linarith only [P.actual_net A G M hx hq hs hsat hm,
    C.turn_budget hx hq hd,C.turned_completion (B:=B) hx]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.straight_cut
