import Reservations.CloudRatioBasis
import Reservations.CloudKruskalPrice
import Reservations.CloudKruskalPremium
import Reservations.CloudCycleBounds

/-! # A joint estimate for the premium, exchanged basis and trace fees

We retain the exact cost of each exception until we have combined the
premium and exchange ledgers. This avoids an error proportional to the
number of surplus edges. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T F : Labels q.final.card} {e : Label q.final.card} {U V : Piece n}
  {S : q.PriceSeed} {B : q.BlockTrees} {w r : ℝ}

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem exact_exceptions (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.shiftedRate U) ≤
      ((1+Paths.Global.T)*(Column.f:ℝ))*(∑ U ∈ M.owners, ((M.exceptional U).card:ℝ)) +
      ∑ U ∈ M.claimants, M.traceRate U := by
  have limit : (1+Paths.Global.T)*(Column.f:ℝ) ≤ ((1+Paths.Global.T)*(Column.f:ℝ)) := le_rfl
  have each (U) (hu : U ∈ M.owners) : M.shiftedRate U ≤ ((1+Paths.Global.T)*(Column.f:ℝ))*((M.exceptional U).card:ℝ) +
      (if U ∈ M.claimants then M.traceRate U else 0) := by
    have h := mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg (α:=ℝ) (M.exceptional U).card)
    split
    next hit =>
      rw [shiftedRate,M.shifted_claim hit,traceRate,traceDue]
      linarith only [h]
    next no =>
      have eq : M.exceptional U = M.fiber U := by
        refine Subset.antisymm (filter_subset _ _) fun e he => ?_
        exact mem_filter.mpr ⟨he,fun c => no (mem_filter.mpr ⟨hu,e,he,c⟩)⟩
      rw [eq] at h ⊢
      unfold shiftedRate
      linarith only [h,mul_le_mul_of_nonneg_left (M.shifted_le_cap hx hq U) tariff_values.2.1]
  have h := sum_le_sum each
  have sub : M.claimants ⊆ M.owners := filter_subset _ _
  rwa [sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at h

def exactStop := 0.00955*((q.twoTerminals J).card:ℝ) +
    0.0573*(M.visibleStops.card:ℝ) +
    ((1+Paths.Global.T)*(Column.f:ℝ))*(∑ U ∈ M.owners, ((M.exceptional U).card:ℝ))

theorem exact_rates (C : M.TracePlan) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.shiftedRate U) + C.offReserve + C.unusedTurns ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) +
      qE*(q.hardLoss J - (q.circuit J).insideLoss) +
      (1+Paths.Global.T)*M.outsideLoss + (∑ V ∈ q.tracePool J, unitVa x V) +
      (∑ W ∈ q.isolates J, C.combined W) + M.exactStop := by
  rw [TracePlan.unusedTurns,exactStop]
  linarith only [M.exact_exceptions hx hq,C.off_claims hx hq]

end BranchBatch

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

theorem cycle_comparison (hx : x ∈ subtourLP n) (hq : q.Full)
    (hsat : A.Saturated) :
    B.optimize.choose.prescribedLoss J + N.outsideLoss + 2*(Column.f:ℝ)*q.cycles J ≤
      P.baseBill A G J + q.hardLoss J + (∑ U ∈ N.owners, N.shiftedDue U) +
      q.cutCredit J + qE*(q.circuit J).insideLoss + (0.093*(liveCount B J:ℝ) - (if liveCount B J=1 then 0.01513 else 0)) := by
  obtain ⟨L⟩ := rimSelection_exists hx N.path.rel (q.portion P.tree J)
  obtain ⟨F,f,keep,fee⟩ := L.rank_fee hx hq N.path.rel N.path.first N.path.tree N.path.keeps
  have comp := P.transferred_comparison A G N L hx hq hsat f keep
  unfold liveCount
  linarith only [comp,fee]

theorem cycle_ledger_net (hx : x ∈ subtourLP n) (hq : q.Full)
    (hsat : A.Saturated) :
    P.localGap A G J - q.cutExtra J + 2*(Column.f:ℝ)*q.cycles J -
      (0.093*(liveCount B J:ℝ) - (if liveCount B J=1 then 0.01513 else 0)) +
      Paths.Global.T*(Column.f:ℝ)*((∑ U ∈ N.owners, ((N.exceptional U).card:ℝ)) -
        (2*(q.spare (B.heavy J) J:ℝ)+4*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1))) +
      qE*(q.hardLoss J - (q.circuit J).insideLoss) +
      B.completionCap J + ((Column.R:ℝ)-1)*((q.isolates J).card:ℝ) +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.320752*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      (1+Paths.Global.T)*N.outsideLoss + q.bridgeCreditAt J + q.directBudget J ≤
        (∑ U ∈ N.owners, N.shiftedRate U) + q.allMarks J +
        0.116013*((P.discounted J).card:ℝ) := by
  have hj := N.path.rel
  have hb := (mem_filter.mp hj.1).1
  have discount : Paths.Global.cs ≤ 0.116013 := by
    norm_num [Paths.Global.cs,Paths.Price.η,Column.rho,Column.v,Column.zeta,Column.mu]
  have close : 1-2*(Column.R:ℝ) ≤ -1.320752 := by
    norm_num [Column.R,Column.B,Column.f,Column.v,Column.zeta,Column.mu,Column.rho]
  have h₀ := min_le_left (P.openCost A G J) (P.countCost A J)
  conv_rhs at h₀ =>
    rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,
      q.rank_decomposition (B.heavy J) hj]
  have positive : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj.1 (B.basis J hb) (q.relevant_two hj))
  have extra : 0 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast q.classes_positive hj.2.1 (B.heavy J))
  have prem := P.cycle_premium A G N hx hq hsat
  rw [RegionalDirections.unused,TestBill.net,baseBill] at prem
  have h₂ := P.cycle_comparison A G N hx hq hsat
  rw [baseBill] at h₂
  rw [cutExtra,localGap,ite_eq_left hj.2,blockNet,RegionalDirections.unused,TestBill.net,BlockTrees.refund]
  rw [allMarks]
  simp only [BranchBatch.shiftedRate,← mul_sum,markValue]
  linarith only [h₀,prem,h₂,
    mul_le_mul_of_nonneg_right missed_rates.2.1 positive,
    mul_le_mul_of_nonneg_right close extra,
    mul_le_mul_of_nonneg_right discount (Nat.cast_nonneg (α:=ℝ) (P.discounted J).card)]

theorem cycle_trace_net (C : N.TracePlan) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hsat : A.Saturated) :
    P.localGap A G J - q.regionalExtra J + 2*(Column.f:ℝ)*q.cycles J -
      (0.093*(liveCount B J:ℝ) - (if liveCount B J=1 then 0.01513 else 0)) +
      Paths.Global.T*(Column.f:ℝ)*((∑ U ∈ N.owners, ((N.exceptional U).card:ℝ)) -
        (2*(q.spare (B.heavy J) J:ℝ)+4*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1))) +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.320752*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      B.completionCap J + q.directBudget J + C.offReserve + C.unusedTurns +
      (∑ U ∈ q.isolates J, unitVa x U) ≤
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J +
      0.116013*((P.discounted J).card:ℝ) + N.exactStop := by
  rw [regionalExtra,offCycleExtra]
  linarith only [P.cycle_ledger_net A G N hx hq hsat,
    N.exact_rates C hx hq,q.tracePool_sum N.path.rel]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.cycle_trace_net

