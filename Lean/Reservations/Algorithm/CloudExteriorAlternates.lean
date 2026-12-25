import CloudExteriorExpense
import Reservations.HitTour
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact alternative-label rewards in an encoded cell. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut Paper.Proposals RecursiveTSP.Pricing
open MetricTSP (edgeVec edgePairs)
set_option maxHeartbeats 1550000
set_option maxRecDepth 7100

def childWeight (n : ℕ) (xs : List ℚ) (P U : Cell) :=
  1 - crossing (n+1) xs U (Paper.Proposals.minus (n+1) P)

def internalSum (n : ℕ) (P U : Cell) (g : Pair → ℚ) :=
  ((edgePairs (n+1)).map fun e => if inward P U e then g e else 0).sum

def offered (s ρ y : ℚ) := decide (s ≤ y) && decide (y < (1+ρ)*s)

def denominatorFor (n : ℕ) (xs costs : List ℚ) (P U : Cell) (s ρ : ℚ) :=
  internalSum n P U fun e =>
    if offered s ρ (entry n costs e) then entry n xs e else 0

def labelReward (s ρ lam z a x c : ℚ) :=
  (if offered s ρ c then min 1 (lam*z) * x / z else 0) * max 0 (a - (c - s))

def alternative (n : ℕ) (xs costs : List ℚ) (P U : Cell) (s ρ lam a : ℚ) :=
  let z := denominatorFor n xs costs P U s ρ
  internalSum n P U fun e =>
    labelReward s ρ lam z a (entry n xs e) (entry n costs e)

variable (n : ℕ) (xs costs : List ℚ) (P U : Cell) (s ρ lam a : ℚ)

theorem childWeight_eq :
    (childWeight n xs P U:ℝ) =
      Panel.weight (edgeVec (n+1) xs) (members (n+1) P) (members (n+1) U) := by
  simp only [childWeight,Rat.cast_sub,Rat.cast_one,Paper.Proposals.crossing_eq,minus_eq,Panel.weight]

theorem internalSum_eq (g : Pair → ℚ) :
    (internalSum n P U g:ℝ) =
      ∑ e ∈ Exchange.inner (members (n+1) P) (members (n+1) U), (g (code e):ℝ) := by
  let D := Exchange.inner (members (n+1) P) (members (n+1) U)
  have same : (edgeFinset (n+1)).filter (· ∈ D) = D := by
    ext e
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => cutEdges_subset_edgeFinset'' _ (mem_inter.mp h).1)
  rw [internalSum,sum_edges,Rat.cast_sum]
  simp only [apply_ite Rat.cast,Rat.cast_zero,inward_renders _ _ _ _,← sum_filter]
  exact congrArg (fun K => ∑ e ∈ K, (g (code e):ℝ)) same

theorem offered_eq (e : Edge (n+1)) :
    offered s ρ (entry n costs (code e)) = true ↔
      e ∈ intervalLabels (edgeVec (n+1) costs) s ρ := by
  simp only [offered,Bool.and_eq_true,decide_eq_true_eq,intervalLabels,mem_filter,mem_univ,
    true_and,←entry_real]
  norm_cast

theorem denominatorFor_eq :
    (denominatorFor n xs costs P U s ρ:ℝ) =
      intervalMass (edgeVec (n+1) xs) (members (n+1) P) (members (n+1) U)
        (intervalLabels (edgeVec (n+1) costs) s ρ) := by
  rw [denominatorFor,internalSum_eq,intervalMass]
  exact sum_congr rfl fun e _ => by
    simp only [apply_ite Rat.cast,Rat.cast_zero,offered_eq,entry_real]

theorem alternative_eq (hx : edgeVec (n+1) xs ∈ subtourLP (n+1)) (hl : 0 ≤ (lam:ℝ)) :
    (alternative n xs costs P U s ρ lam a:ℝ) =
      (alternateLaw (intervalLabels (edgeVec (n+1) costs) s ρ) hx hl
        (members (n+1) P) (members (n+1) U)).avg (fun w => match w with
          | .none => 0
          | .some e => max 0 ((a:ℝ) - (edgeVec (n+1) costs e.val - s))) := by
  rw [alternative,internalSum_eq,Law.avg,Fintype.sum_option]
  simp only [mul_zero,zero_add]
  rw [← sum_coe_sort (Exchange.inner (members (n+1) P) (members (n+1) U))
      (fun e => (labelReward s ρ lam (denominatorFor n xs costs P U s ρ) a
        (entry n xs (code e)) (entry n costs (code e)):ℝ))]
  refine sum_congr rfl fun e _ => ?_
  simp only [labelReward,alternateLaw,alternateWeight,Rat.cast_mul,apply_ite Rat.cast,
    Rat.cast_div,Rat.cast_min,Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_sub,
    denominatorFor_eq,offered_eq,entry_real]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.alternative_eq
