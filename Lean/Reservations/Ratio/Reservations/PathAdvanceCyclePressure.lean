import Reservations.PathAdvanceCycleIncidence

/-!
# Crediting each heavy cycle while keeping the signed pendant budget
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

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem all_incidence (C : q.CycleSet J) (hx : x ∈ subtourLP n) :
    0.1725*(C.insideLoss + C.interiorFee) ≤ qE*q.hardLoss J + M.looseLoss +
      0.0783*(((∑ U ∈ q.terminals J, q.valence H U):ℕ):ℝ) := by
  have h := sum_le_sum (s:=C.interior) fun _ hu => M.local_incidence C hx hu
  rw [← mul_sum,sum_add_distrib,C.interior_fee_sum,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← sum_filter] at h
  have hi : (∑ U ∈ C.interior, q.loss U) ≤ q.hardLoss J := by
    rw [q.hard_eq M.path.rel]
    exact sum_le_sum_of_subset_of_nonneg C.in_subset
      (fun U hu _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2))
  have hl : (∑ U ∈ C.interior.filter (· ∈ M.loose), q.loss U) ≤ M.looseLoss :=
    sum_le_sum_of_subset_of_nonneg (fun U hu => (mem_filter.mp hu).2)
      (fun _ hu _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp (M.loose_sub hu)).2))
  have hp : (∑ U ∈ C.interior, ((q.terminalPeers H J U).card:ℝ)) ≤
      (((∑ U ∈ q.terminals J, q.valence H U):ℕ):ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((sum_le_sum_of_subset_of_nonneg C.in_subset
      (fun U _ _ => Nat.zero_le _)).trans M.path.peers)
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi qe_nonneg) hl)
    (mul_le_mul_of_nonneg_left hp (by norm_num)))

theorem cycle_pressure (hx : x ∈ subtourLP n) (hq : q.Full) :
    0.2093*(q.cycles J:ℝ) - 0.214*((q.spare H J:ℝ)+(q.heavyClasses H J).card) ≤
      qE*q.hardLoss J + M.looseLoss + q.pressureCredit J := by
  let C := q.circuit J
  have hj := M.path.rel
  have b := M.path
  have pos := circuit_rate.1.weight_nn
  have credit := q.weight_le_credit J pos
    (circuit_rate.2.1.trans weight_limits.2.1)
  rw [max_eq_right (sub_nonpos.mpr circuit_rate.2.1),zero_mul,sub_zero] at credit
  have exposed := mul_le_mul_of_nonneg_left (exposure_inside hx hq hj.1) pos
  have live := mul_le_mul_of_nonneg_left (C.live_pressure hj b.first) pos
  have h := M.all_incidence C hx
  have price := mul_le_mul_of_nonneg_right circuit_rate.2.2
    (add_nonneg (Nat.cast_nonneg (α:=ℝ) (C.liveStrings H).card)
      (Nat.cast_nonneg (α:=ℝ) (q.cycles J)))
  have t := q.classes_bound hj.1 b.base (q.relevant_two hj)
  have u := q.unbroken_count hj b.base b.tree b.keeps
  have l := card_le_card (show C.liveStrings H ⊆ q.unbroken H J from filter_subset _ _)
  have count : ((C.liveStrings H).card:ℝ) + (q.isolates J).card +
      (q.heavyClasses H J).card ≤ (q.terminals J).card := by
    exact_mod_cast (show (C.liveStrings H).card + (q.isolates J).card +
      (q.heavyClasses H J).card ≤ (q.terminals J).card by omega)
  have total : (((∑ V ∈ q.terminals J, q.valence H V):ℕ):ℝ) + 2*((q.isolates J).card:ℝ) +
      2*((q.heavyClasses H J).card:ℝ) = 2*((q.terminals J).card:ℝ) + (q.cycles J:ℝ) := by
    exact_mod_cast b.terminal_count
  unfold spare
  push_cast
  unfold C at live h price count
  linarith only [credit,exposed,live,h,price,count,total]

end BranchBatch

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

include M in
theorem loose_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) :
    P.localGap A G J + qE*q.hardLoss J + q.pressureCredit J + B.completionCap J + 0.160*((q.isolates J).card:ℝ) +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      (1+Paths.Global.T)*M.looseLoss + q.bridgeCreditAt J + q.directBudget J ≤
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
  have h₁ : B.prescribedLoss J + M.looseLoss ≤ P.baseBill A G J + q.hardLoss J +
      ∑ U ∈ M.owners, M.due U := by
    rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1]
    exact M.loose_ledger (A.blocks J hj.1) G hx hq (hsat J hj.1)
  rw [baseBill] at h₁
  rw [localGap,ite_eq_left hj.2,blockNet,RegionalDirections.unused,TestBill.net]
  rw [allMarks]
  simp only [BranchBatch.rate,← mul_sum,markValue]
  linarith only [h₀,ht,mul_le_mul_of_nonneg_left h₁ tariff_values.2.1,
    B.refund_nn hb,

    mul_nonneg qe_nonneg (q.hard_nn hx J),mul_le_mul_of_nonneg_left hd tariff_values.1,
    mul_le_mul_of_nonneg_right missed_rates.2.1 (Nat.cast_nonneg (α:=ℝ) (q.isolates J).card),
    mul_le_mul_of_nonneg_right missed_rates.2.1 positive,
    mul_le_mul_of_nonneg_right missed_rates.2.2.1 extra]

include M in
theorem cycle_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) :
    P.localGap A G J + B.completionCap J + 0.160*((q.isolates J).card:ℝ) +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.2093*(q.cycles J:ℝ) + q.directBudget J ≤
        (∑ U ∈ M.owners, M.rate U) + q.allMarks J +
          0.214*((q.spare (B.heavy J) J:ℝ)+(q.heavyClasses (B.heavy J) J).card) := by
  have ht : 0 ≤ Paths.Global.T := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu]
  linarith only [P.loose_net A G M hx hq hs hsat,M.cycle_pressure hx hq,
    q.bridgeCreditAt_nn hx M.path.rel.1,mul_nonneg ht (M.loose_nn hx)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.cycle_net
