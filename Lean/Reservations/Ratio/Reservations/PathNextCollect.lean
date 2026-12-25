import Reservations.PathNextPaired

/-!
# §6.7. Collecting the isolate charges on the actual price run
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

def receipts (W) := ∑ U ∈ M.singles, solo (q.bond q.F U W)
def demand (W) := M.receipts W + ∑ U ∈ M.doubles, M.doubleFee U W
def unmet (W) := ∀ U ∈ J ∩ q.ordinary, min 1 (q.bond q.F U W) < M.demand W

theorem collective (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + M.freeLoss + q.bridgeCreditAt J +
      ∑ W ∈ q.isolates J, M.demand W := by
  have h := sum_le_sum (s:=M.doubles) fun _ hu => M.double_bill hx hq hu
  rw [sum_add_distrib,← sum_mul,sum_comm (s:=M.doubles) (t:=q.isolates J)] at h
  have hs := M.single_bill hx hq
  simp only [singleFees] at hs
  rw [sum_comm (s:=M.singles) (t:=q.isolates J)] at hs
  have h₀ : (∑ U ∈ M.doubles, ((q.stake H T J U).card:ℝ)) + (M.singles.card:ℝ)
      ≤ (q.isolates J).card := by exact_mod_cast M.charge_count
  have he := mul_le_mul_of_nonneg_right h₀ betaFacts.2.2.2.2.2.2.2.1
  rw [← sum_sdiff M.single_sub,← doubles]
  simp only [demand,receipts,sum_add_distrib]
  linarith only [h,hs,he]

theorem collect {B : q.BlockTrees} (hx : x ∈ subtourLP n)
    (h : ∀ W ∈ q.isolates J, ¬M.unmet W) :
    (∑ W ∈ q.isolates J, M.demand W) ≤ B.completionCap J := by
  unfold unmet at h
  push Not at h
  choose! p hp hh using h
  exact (sum_le_sum hh).trans (capped_stars hx M.path.g.rel.1 p hp Subset.rfl)

end MissBatch
namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem unmet_charge (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) :
    ∃ W ∈ q.isolates J, M.unmet W := by
  by_contra! no
  have g := P.actual_rates A G M hx hq hs hsat hm
  have h₁ := mul_nonneg MissBatch.rate_constants.2.2.2 (M.free_nn hx)
  linarith only [h,g,h₁,M.collective hx hq,M.collect (B:=B) hx no]

end PriceRun
namespace MissBatch

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.collective
