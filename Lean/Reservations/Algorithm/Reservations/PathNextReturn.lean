import Reservations.PathNextInner

/-!
# §6.7. Keep the unused bridge credit at isolated terminals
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

namespace MissBatch
open Paths.Price (eps z₀ X₀)
variable (M : q.MissBatch H T J)


namespace Intervals
variable {M} (A : M.Intervals)

theorem outside_credit (hx : x ∈ subtourLP n) :
    (∑ U ∈ M.singles, A.cost U) + (∑ W ∈ q.isolates J, unitVa x W) ≤ q.bridgeCreditAt J := by
  have hs : q.isolates J ⊆ J := (filter_subset _ _).trans (q.terminal_sub J)
  have hn (U) (hu : U ∈ M.singles) : A.far U ∈ J \ q.isolates J :=
    mem_sdiff.mpr ⟨A.far_mem hu,(A.segment U hu).apart⟩
  rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from
    ⟨M.path.g.rel,M.path.zero⟩),← sum_sdiff hs,
    ← sum_fiberwise_of_maps_to (g:=A.far) hn A.cost]
  exact add_le_add (sum_le_sum fun _ hz => A.far_cap hx (mem_sdiff.mp hz).1) le_rfl

end Intervals

theorem single_refund (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.singles, M.rate U) + (∑ W ∈ q.isolates J, unitVa x W) ≤
      (M.singles.card:ℝ)*((Column.R:ℝ)-1) + M.freeLoss + q.bridgeCreditAt J +
      ∑ U ∈ M.singles, M.singleFees U := by
  obtain ⟨A⟩ := M.has_intervals
  have h := sum_le_sum (s:=M.singles) fun _ hu => A.spread hx hq hu
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left (A.coverage hx) betaFacts.2.1
  have hb : 2*(Paths.Price.bp:ℝ) ≤ 1 := by linarith only [betaFacts.2.1,betaFacts.2.2.1]
  linarith only [h,hh,A.outside_credit hx,mul_le_mul_of_nonneg_right hb (M.free_nn hx)]


def short (W) := ∀ U ∈ J ∩ q.ordinary,
    min 1 (q.bond q.F U W) + unitVa x W < M.demand W

theorem refund_total (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) + (∑ W ∈ q.isolates J, unitVa x W) ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + M.freeLoss + q.bridgeCreditAt J +
      ∑ W ∈ q.isolates J, M.demand W := by
  have h := sum_le_sum (s:=M.doubles) fun _ hu => M.double_bill hx hq hu
  rw [sum_add_distrib,← sum_mul,sum_comm (s:=M.doubles) (t:=q.isolates J)] at h
  have hs := M.single_refund hx hq
  simp only [singleFees] at hs
  rw [sum_comm (s:=M.singles) (t:=q.isolates J)] at hs
  have h₀ : (∑ U ∈ M.doubles, ((q.stake H T J U).card:ℝ)) + (M.singles.card:ℝ)
      ≤ (q.isolates J).card := by exact_mod_cast M.charge_count
  have he := mul_le_mul_of_nonneg_right h₀ betaFacts.2.2.2.2.2.2.2.1
  rw [← sum_sdiff M.single_sub,← doubles]
  simp only [demand,receipts,sum_add_distrib]
  linarith only [h,hs,he]

theorem refund_bound {B : q.BlockTrees} (hx : x ∈ subtourLP n)
    (h : ∀ W ∈ q.isolates J, ¬M.short W) :
    (∑ W ∈ q.isolates J, M.demand W) ≤ B.completionCap J + ∑ W ∈ q.isolates J, unitVa x W := by
  unfold short at h
  push Not at h
  choose! p hp hh using h
  have h₁ := sum_le_sum hh
  rw [sum_add_distrib] at h₁
  exact h₁.trans (add_le_add (capped_stars hx M.path.g.rel.1 p hp Subset.rfl) le_rfl)

end MissBatch
namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem short_charge (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) :
    ∃ W ∈ q.isolates J, M.short W := by
  by_contra! no
  have g := P.actual_rates A G M hx hq hs hsat hm
  have h₁ := mul_nonneg MissBatch.rate_constants.2.2.2 (M.free_nn hx)
  linarith only [h,g,h₁,M.refund_total hx hq,M.refund_bound (B:=B) hx no]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.short_charge
