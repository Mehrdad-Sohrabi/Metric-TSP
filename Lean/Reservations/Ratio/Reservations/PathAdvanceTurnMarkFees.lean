import Reservations.PathAdvanceTurnFinish

/-!
# Costs at an isolate with or without ordinary contacts

The marked-isolate calculation only needs a coarse bound on the reverse
receipts. There are at most five of them, and at a terminal without
ordinary contacts only the two new ones can contribute.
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

def noOrdinaryTouch (q : Schedule R R.children) (J : Finset (Piece n)) (W : Piece n) : Prop :=
  ∀ V ∈ J ∩ q.ordinary, ¬R.graph.Adj V W

namespace MissBatch
open Paths.Price (eps)

theorem mark_coefficients :
    0 ≤ 1+Paths.Global.T-0.8 ∧
    (1+Paths.Global.T-0.8)*(2*(Column.f:ℝ)) ≤ (Column.R:ℝ)-1 ∧
    2.4*(Paths.Price.bp:ℝ)+0.8 ≤ 1.5 ∧
    (eps:ℝ) ≤ 0.048 ∧ 0.4*(eps:ℝ) ≤ 0.0191 := by
  norm_num [Paths.Global.T,Paths.Price.T,Paths.Price.bp,eps,Column.R,Column.B,
    Column.f,Column.v,Column.zeta,Column.mu,Column.rho]

theorem paired_eighty {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : paired k z ≤ 0.8*z := by
  refine (paired_le _ _).trans (max_le (mul_nonneg (by norm_num) hz) ?_)
  have h := mul_le_mul_of_nonneg_left (min_le_left (2*(Column.f:ℝ)) z)
    mark_coefficients.1
  linarith only [h,mark_coefficients.2.1,min_le_right (2*(Column.f:ℝ)) z]

variable (M : q.MissBatch H T J)

theorem double_ceiling (hx : x ∈ subtourLP n) {z : ℝ} (hz : 0 ≤ z)
    (peak : ∀ U ∈ J ∩ q.ordinary, q.bond q.F U W ≤ z) :
    (∑ U ∈ M.doubles, M.doubleFee U W) ≤ 0.8*z := by
  by_cases yes : ∃ U ∈ M.doubles, W ∈ q.stake H T J U
  · obtain ⟨U,hu,uw⟩ := yes
    have eq := M.paired_demand hu uw
    rw [demand] at eq
    have val := (paired_eighty (q.bond_nn hx q.F U W) (q.stake H T J U).card).trans
      (mul_le_mul_of_nonneg_left (peak U (M.sub (M.double_sub hu))) (by norm_num))
    linarith only [eq,val]
  push Not at yes
  rw [sum_eq_zero (fun U hu => show M.doubleFee U W = 0 from ite_eq_right (yes U hu))]
  exact mul_nonneg (by norm_num) hz

namespace Intervals
variable {M} (A : M.Intervals)

theorem turned_count (hw : W ∈ q.isolates J) :
    A.turned W ≤ 0.8*M.receipts W + ((M.senders W).card:ℝ)*(0.2*eps) +
      ((A.newcomers W).card:ℝ)*(0.2*eps) := by
  have each (V) (vs : V ∈ M.singles) :
      A.portion V W ≤ 0.8*solo (q.bond q.F V W) +
      (if W ∈ q.neighbors V then (0.2:ℝ)*eps else 0) +
      (if W ∉ q.neighbors V ∧ W ∈ q.neighbors (A.atTip V) then (0.2:ℝ)*eps else 0) := by
    have top : solo (q.bond q.F (A.atTip V) W) ≤ (eps:ℝ) := min_le_left _ _
    rw [portion]
    by_cases old : W ∈ q.neighbors V
    · rw [ite_eq_left old,ite_eq_right (fun h => h.1 old),add_zero]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left top (by norm_num))
    rw [ite_eq_right old,add_zero]
    by_cases new : W ∈ q.neighbors (A.atTip V)
    · rw [ite_eq_left (And.intro old new)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left top (by norm_num))
    rw [ite_eq_right (fun h => new h.2),missing_solo M hw new,mul_zero]
  have h := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  exact h

theorem due_coarse (hx : x ∈ subtourLP n) (hw : W ∈ q.isolates J) {z : ℝ} (hz : 0 ≤ z)
    (peak : ∀ U ∈ J ∩ q.ordinary, q.bond q.F U W ≤ z) :
    A.totalDue W ≤ 1.5*z+0.048 := by
  have old : ((M.senders W).card:ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card M.senders_crowd).trans (M.crowd_le hw)
  have new : ((A.newcomers W).card:ℝ) ≤ 2 := by exact_mod_cast A.new_count hw
  have fee := (M.receipts_peak hw peak).trans
    (mul_le_mul_of_nonneg_right old (mul_nonneg betaFacts.2.1 hz))
  rw [totalDue]
  linarith only [fee,A.turned_count hw,M.double_ceiling hx hz peak,
    mul_le_mul_of_nonneg_right old betaFacts.1,mul_le_mul_of_nonneg_right new betaFacts.1,
    mul_le_mul_of_nonneg_right mark_coefficients.2.2.1 hz,mark_coefficients.2.2.2.1]

theorem due_untouched (hx : x ∈ subtourLP n) (hw : W ∈ q.isolates J)
    (off : q.noOrdinaryTouch J W) : A.totalDue W ≤ 0.0191 := by
  have peak (U) (hu : U ∈ J ∩ q.ordinary) : q.bond q.F U W ≤ 0 :=
    le_of_eq (ite_eq_right (fun h => off U hu (q.indexed_le Subset.rfl h)))
  have empty : M.senders W = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨V,hv⟩ =>
    off _ (M.sub (M.single_sub (mem_filter.mp hv).1)) (q.neighbors_mem (mem_filter.mp hv).2).2
  have h := A.turned_count hw
  rw [empty,card_empty,Nat.cast_zero,zero_mul,add_zero] at h
  have zero : M.receipts W = 0 := by rw [M.as_senders hw,empty,sum_empty]
  have new : ((A.newcomers W).card:ℝ) ≤ 2 := by exact_mod_cast A.new_count hw
  rw [totalDue]
  linarith only [h,zero,M.double_ceiling hx le_rfl peak,
    mul_le_mul_of_nonneg_right new betaFacts.1,mark_coefficients.2.2.2.2]

end Intervals
end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.due_coarse
