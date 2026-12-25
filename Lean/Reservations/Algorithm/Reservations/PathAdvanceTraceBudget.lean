import Reservations.PathAdvanceTraceMove

/-!
# Only cheap unmarked moves can overcome the acyclic surplus

Each uncovered unit after the existing rebate needs a separate
unmarked isolated leaf with a cheaper alternative than the threshold.
This statement concerns the actual price run.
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

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

def attachmentRoom (_P : PriceRun S B) (J : Finset (Piece n)) :=
  q.cutDeficit J + 0.646*(q.spare (B.heavy J) J:ℝ) +
    0.176*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
    0.18*(((q.isolates J ∩ q.marked J).card):ℝ) -
    0.365*(((q.marked J \ q.isolates J).card):ℝ)

theorem tight_price (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (zero : q.cycles J = 0) :
    P.localGap A G J - q.cutDeficit J + P.attachmentRoom J ≤
      (N.tightLeaves.card:ℝ)*0.019071 := by
  unfold attachmentRoom
  linarith only [P.trace_net A G N zero hx hq hs hsat,N.tight_forest hx hq]

theorem cheap_price (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (zero : q.cycles J = 0)
    (positive : 0 < P.shortfall A G J) :
    P.attachmentRoom J < ((P.cheapLeaves N).card:ℝ)*0.019071 := by
  obtain ⟨_,_,rate⟩ := P.shortfall_rebate A G hx positive
  have cost := P.costly_total N hx hq hs zero
  have paid := mul_le_mul_of_nonneg_left (P.tight_price A G N hx hq hs hsat zero) v_pos.le
  have sub : P.cheapLeaves N ⊆ N.tightLeaves := filter_subset _ _
  have count := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card sub)
  rw [Nat.cast_add] at count
  rw [← count] at paid
  apply lt_of_mul_lt_mul_left _ v_pos.le
  linarith only [cost,rate,paid,P.softMargin_nn A G J]

theorem many_cheap (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) (zero : q.cycles J = 0)
    (none : (q.marked J \ q.isolates J).card = 0) :
    10 ≤ (P.cheapLeaves N).card ∧
      ((q.heavyClasses (B.heavy J) J).card = 1 → 34 ≤ (P.cheapLeaves N).card) := by
  have h := P.cheap_price A G N hx hq hs hsat zero pos
  rw [attachmentRoom,none,Nat.cast_zero] at h
  have hr := N.path.rel
  have cut := q.cutDeficit_nn (mem_filter.mp hr.1).1
  have act : 0 < P.offPathUnits A G J := by
    by_contra! empty
    have old := P.offPath_limit A G hx hq hs hf hsat hp J
    rw [Nat.eq_zero_of_le_zero empty,Nat.cast_zero,mul_zero,mul_zero] at old
    exact pos.not_ge old
  have ne := (P.offPath_support A G act).2.1
  have classes := q.classes_positive hr.2.1 (B.heavy J)
  have room := q.classes_bound hr.1 N.path.base (q.relevant_two hr)
  have hm := Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card
  have u : (1:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by exact_mod_cast classes
  have ha : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hr.1 N.path.base (q.relevant_two hr))
  have one (eq : (q.heavyClasses (B.heavy J) J).card = 1) : 34 ≤ (P.cheapLeaves N).card := by
    have ha' : (1:ℝ) ≤ (q.spare (B.heavy J) J:ℝ) := by
      exact_mod_cast (show 1 ≤ q.spare (B.heavy J) J by unfold spare; omega)
    by_contra! small
    have low : ((P.cheapLeaves N).card:ℝ) ≤ 33 := by
      exact_mod_cast (show (P.cheapLeaves N).card ≤ 33 by omega)
    linarith only [cut,low,ha',u,h,hm]
  refine ⟨?_,one⟩
  by_cases eq : (q.heavyClasses (B.heavy J) J).card = 1
  · exact le_trans (by decide : 10 ≤ 34) (one eq)
  have u' : (2:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by
    exact_mod_cast (show 2 ≤ (q.heavyClasses (B.heavy J) J).card by omega)
  by_contra! small
  have low : ((P.cheapLeaves N).card:ℝ) ≤ 9 := by
    exact_mod_cast (show (P.cheapLeaves N).card ≤ 9 by omega)
  linarith only [cut,low,ha,u',h,hm]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.many_cheap
