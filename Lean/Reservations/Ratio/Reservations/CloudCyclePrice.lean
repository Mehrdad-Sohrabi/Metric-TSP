import Reservations.CloudCycleLedger
import Reservations.PathAdvanceEndCycles

/-!
# A joint price bound for live cycles and pendant traces

The weight may be chosen after obtaining the branch assignment.
Both comparison ledgers use that assignment, one with the actual
prescribed basis and the other with the exchanged basis.
-/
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

def shiftedRate (U) := (1+Paths.Global.T)*M.shiftedDue U

theorem shifted_exceptions (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.shiftedRate U) ≤
      0.20812*(∑ U ∈ M.owners, ((M.exceptional U).card:ℝ)) +
      ∑ U ∈ M.claimants, M.traceRate U := by
  have limit : (1+Paths.Global.T)*(Column.f:ℝ) ≤ 0.20812 := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.f,Column.v,Column.zeta,Column.mu,Column.rho]
  have each (U) (hu : U ∈ M.owners) : M.shiftedRate U ≤ 0.20812*((M.exceptional U).card:ℝ) +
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

def stopPrice := 0.00955*((q.twoTerminals J).card:ℝ) +
    0.0573*(M.visibleStops.card:ℝ) +
    0.20812*(∑ U ∈ M.owners, ((M.exceptional U).card:ℝ))

theorem shifted_rates (C : M.TracePlan) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.shiftedRate U) + C.offReserve + C.unusedTurns ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) +
      qE*(q.hardLoss J - (q.circuit J).insideLoss) +
      (1+Paths.Global.T)*M.outsideLoss + (∑ V ∈ q.tracePool J, unitVa x V) +
      (∑ W ∈ q.isolates J, C.combined W) + M.stopPrice := by
  rw [TracePlan.unusedTurns,stopPrice]
  linarith only [M.shifted_exceptions hx hq,C.off_claims hx hq]

end BranchBatch

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

theorem shifted_comparison (hx : x ∈ subtourLP n) (hq : q.Full)
    (hsat : A.Saturated) (ht : 3 ≤ (q.terminals J).card)
    (hw : HeavyDirections.IncidenceRate w r) (hle : w ≤ wi) :
    B.optimize.choose.prescribedLoss J + N.outsideLoss + liveCredit B J w r ≤
      P.baseBill A G J + q.hardLoss J + (∑ U ∈ N.owners, N.shiftedDue U) +
      q.pressureCredit J + qE*(q.circuit J).insideLoss := by
  have hj := N.path.rel
  have hb := (mem_filter.mp hj.1).1
  let b := A.blocks J hj.1
  have first := N.path.first
  obtain ⟨F,E,g⟩ := b.dirs.shift_exists hj first N.path.tree N.path.keeps (hsat J hj.1)
  have locked : B.locked J ⊆ F :=
    inter_subset_right.trans (q.pinned_inside hj first g.preserve)
  have hd := B.optimize.choose_spec.exchanged hb g.basis locked
  have bill := N.outside_shifted b G g hx hq (hsat J hj.1)
  have cost := g.interior_charge hw (q.circuit J) hx hj first N.path.tree N.path.keeps ht
  have charged := mul_le_mul_of_nonneg_left (exposure_inside hx hq hj.1) hw.weight_nn
  have credit := q.weight_le_credit J hw.weight_nn hle
  rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1,liveCredit,chargedCount,liveCount]
  unfold b at bill
  linarith only [hd,bill,cost,charged,credit]

theorem shifted_ledger_net (hx : x ∈ subtourLP n) (hq : q.Full)
    (hsat : A.Saturated) (ht : 3 ≤ (q.terminals J).card)
    (hw : HeavyDirections.IncidenceRate w r) (hle : w ≤ wi) :
    P.localGap A G J + liveCredit B J w r +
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
  have prem := P.branch_premium A G N hx hq
  rw [RegionalDirections.unused,TestBill.net] at prem
  have h₁ : B.prescribedLoss J + N.outsideLoss ≤ P.baseBill A G J + q.hardLoss J +
      ∑ U ∈ N.owners, N.shiftedDue U := by
    rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1]
    exact N.outside_original (A.blocks J hj.1) G hx hq (hsat J hj.1)
  have h₂ := P.shifted_comparison A G N hx hq hsat ht hw hle
  have hT : 0 ≤ Paths.Global.T := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu]
  rw [baseBill] at h₁ h₂
  rw [localGap,ite_eq_left hj.2,blockNet,RegionalDirections.unused,TestBill.net,BlockTrees.refund]
  rw [allMarks]
  simp only [BranchBatch.shiftedRate,← mul_sum,markValue]
  linarith only [h₀,prem,mul_le_mul_of_nonneg_left h₁ hT,h₂,
    mul_le_mul_of_nonneg_right missed_rates.2.1 positive,
    mul_le_mul_of_nonneg_right close extra,
    mul_le_mul_of_nonneg_right discount (Nat.cast_nonneg (α:=ℝ) (P.discounted J).card)]

theorem shifted_trace_net (C : N.TracePlan) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hsat : A.Saturated) (ht : 3 ≤ (q.terminals J).card)
    (hw : HeavyDirections.IncidenceRate w r) (hle : w ≤ wi) :
    P.localGap A G J - q.offCycleExtra J + liveCredit B J w r +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.320752*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      B.completionCap J + q.directBudget J + C.offReserve + C.unusedTurns +
      (∑ U ∈ q.isolates J, unitVa x U) ≤
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J +
      0.116013*((P.discounted J).card:ℝ) + N.stopPrice := by
  rw [offCycleExtra]
  linarith only [P.shifted_ledger_net A G N hx hq hsat ht hw hle,
    N.shifted_rates C hx hq,q.tracePool_sum N.path.rel]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.shifted_trace_net
