import Reservations.PathAdvanceBranchPaid

/-!
# Signed cost of a block with arbitrary cycles

The signed accounting allows any number of heavy components and
terminal vertices. The premium gap pays the extra factor on the signed
bill, leaving no contribution from the skipped-link allowance itself.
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
open Paths.Polygon.Problem (ρ)

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

include M in
theorem branch_premium (hx : x ∈ subtourLP n) (hq : q.Full) :
    Paths.Global.T * (A.unused G J - 2*(Column.f:ℝ)*q.skipSlots (B.heavy J) J) ≤ P.xp A G J := by
  have hj := M.path.rel
  have hh := (A.blocks J hj.1).simple_premium G S.book P.labels hx hq M.path.base.sub
  have saved : 0 ≤ ∑ e ∈ q.heavyPool J \ B.heavy J, S.book.available x e := by
    refine sum_nonneg fun e he => ?_
    have hs := (mem_inter.mp (mem_sdiff.mp he).1).1
    have hf := (mem_filter.mp hs).1
    have hz := q.prescribed_bound hx hq e (mem_union_left _ hs)
    exact (mul_nonneg (mul_nonneg (by norm_num) Incidence.paperPolicy.nonneg)
      (S.book.average_range hx hf hz).1).trans (S.book.two_f_available hx hf hz)
  rw [xp,show Paths.Global.T = ρ/(Column.v:ℝ) by simp [Paths.Global.T,Paths.Price.T,ρ],
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ v_pos.le
  rw [RegionalDirections.premiumGap,RegionalDirections.priorAt,dite_eq_left hj.1,
    RegionalDirections.unused,BlockTrees.prescribedLoss]
  linarith only [hh,saved]


theorem branch_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) :
    P.localGap A G J + qE*q.hardLoss J + B.completionCap J + 0.160*((q.isolates J).card:ℝ) +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      (1+Paths.Global.T)*M.freeLoss + q.bridgeCreditAt J + q.directBudget J ≤
        (∑ U ∈ M.owners, M.rate U) + q.allMarks J := by
  have hj := M.path.rel
  have hb := (mem_filter.mp hj.1).1
  have hd : ((P.discounted J).card:ℝ) + 1 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) :=
    by exact_mod_cast P.discount_count hs hj.1 hj.2.1
  have h₀ := min_le_left (P.openCost A G J) (P.countCost A J)
  conv_rhs at h₀ =>
    rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,
      q.rank_decomposition (B.heavy J) hj]
  have positive : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj.1 (B.basis J hb) (q.relevant_two hj))
  have extra : 0 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast q.classes_positive hj.2.1 (B.heavy J))
  have ht := P.branch_premium A G M hx hq
  rw [RegionalDirections.unused,TestBill.net] at ht
  have h₁ : B.prescribedLoss J + M.freeLoss ≤ P.baseBill A G J + q.hardLoss J +
      ∑ U ∈ M.owners, M.due U := by
    rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1]
    exact M.ledger (A.blocks J hj.1) G hx hq (hsat J hj.1)
  rw [baseBill] at h₁
  rw [localGap,ite_eq_left hj.2,blockNet,RegionalDirections.unused,TestBill.net]
  rw [allMarks]
  simp only [BranchBatch.rate,← mul_sum,markValue]
  linarith only [h₀,ht,mul_le_mul_of_nonneg_left h₁ tariff_values.2.1,
    B.refund_nn hb,q.pressureCredit_nn J,

    mul_nonneg qe_nonneg (q.hard_nn hx J),mul_le_mul_of_nonneg_left hd tariff_values.1,
    mul_le_mul_of_nonneg_right missed_rates.2.1 (Nat.cast_nonneg (α:=ℝ) (q.isolates J).card),
    mul_le_mul_of_nonneg_right missed_rates.2.1 positive,
    mul_le_mul_of_nonneg_right missed_rates.2.2.1 extra]

include M in
theorem branch_claimants (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) :
    P.localGap A G J + 0.160*((q.isolates J).card:ℝ) + 0.742*(q.spare (B.heavy J) J:ℝ) +
      0.368*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) + q.directBudget J ≤
        0.209*(M.claimants.card:ℝ) + q.allMarks J + 0.418*(q.cycles J:ℝ) := by
  linarith only [P.branch_net A G M hx hq hs hsat,M.branch_rates hx hq,
    mul_nonneg qe_nonneg (q.hard_nn hx J),q.bridgeCreditAt_nn hx M.path.rel.1,
    mul_nonneg tariff_values.2.1 (M.free_nn hx)]

theorem cycle_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.localGap A G J + 0.742*(q.spare (B.heavy J) J:ℝ) +
      0.368*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) ≤
        0.049*((q.isolates J).card:ℝ) + 0.365*((q.marked J).card:ℝ) +
        0.418*(q.cycles J:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  have card : (N.claimants.card:ℝ) ≤ ((q.isolates J).card:ℝ) := by exact_mod_cast N.claim_count
  linarith only [P.branch_claimants A G N hx hq hs hsat,card,mark_cost_le hx hq hj.1,
    mul_le_mul_of_nonneg_right tariff_values.2.2.2.1 (Nat.cast_nonneg (α:=ℝ) (q.marked J).card),
    q.direct_nonneg hx hq hj.1]

theorem branch_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (hz : q.cycles J = 0) :
    P.localGap A G J + 0.742*(q.spare (B.heavy J) J:ℝ) +
      0.368*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) ≤
        0.049*((q.isolates J).card:ℝ) + 0.365*((q.marked J).card:ℝ) := by
  simpa [hz] using P.cycle_limit A G hx hq hs hsat hj

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.branch_limit
