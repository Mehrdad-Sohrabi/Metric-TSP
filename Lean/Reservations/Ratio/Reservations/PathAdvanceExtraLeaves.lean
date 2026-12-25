import Reservations.PathAdvanceExtraRank

/-!
# Charging each pendant directly

Simple claims use one pendant with a flat allowance. Double claims
use the sum of clipped bonds over their own pendant sets. At marked
isolates the resulting charge leaves at least .151 in direct rank.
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

def leafBill (q : Schedule R R.children) (J : Finset (Piece n)) (W : Piece n) : ℝ :=
  if W ∈ q.marked J then 0.209 + 0.350*q.delta W (usable R.graph J W) else 0.418

theorem leafBill_lower (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) (W) :
    0.209 ≤ q.leafBill J W := by
  unfold leafBill
  split
  next hw => linarith only [q.mark_delta hx hq hj hw]
  norm_num

theorem leaf_clipped (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (wi : W ∈ q.isolates J) :
    (1+Paths.Global.T)*min (2*(Column.f:ℝ)) (q.bond q.F U W) ≤ q.leafBill J W := by
  unfold leafBill
  split
  next hw =>
    have low : q.delta W (usable R.graph J W) ≤ 0.231 := by
      have mark := mul_nonneg Schedule.theta_pos.le (mem_filter.mp hw).2.2.2.2.le
      have bound : Schedule.D₀ ≤ (0.231:ℝ) := by
        norm_num [Schedule.D₀,Incidence.paperPolicy,Column.f,Column.theta]
      linarith only [mark,bound,q.mark_eq W (usable R.graph J W)]
    have lim : 1+Paths.Global.T ≤ (1.253:ℝ) := by
      norm_num [Paths.Global.T,Paths.Price.T,Column.zeta,Column.v,Column.rho,Column.mu]
    refine le_trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (marked_ordinary_bond hx hq hj hw wi hu)) tariff_values.2.1) ?_
    linarith only [low,mul_le_mul_of_nonneg_right lim (q.mark_delta hx hq hj hw).le]
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) tariff_values.2.1) ?_
  have h := missed_rates.1
  unfold untestedRate at h
  linarith only [h]

theorem leaf_rebate (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hw : W ∈ q.isolates J ∩ q.marked J) :
    q.leafBill J W + (Column.R:ℝ)*q.markValue J W + 0.151 ≤
      ((Column.R:ℝ)-1) + 1.986*q.height J W := by
  obtain ⟨wi,wm⟩ := mem_inter.mp hw
  have pos := (mem_filter.mp wm).2.2.2.2.le
  have nz := (q.mark_delta hx hq hj.1 wm).le
  have lim : 0.230 ≤ Schedule.D₀ ∧ 2*Incidence.paperPolicy.θ ≤ 0.732 ∧
      (1.16:ℝ) ≤ Column.R ∧ (0.770:ℝ) ≤ Paths.Price.ν := by
    norm_num [Schedule.D₀,Incidence.paperPolicy,Paths.Price.ν,Paths.Price.τ,Paths.Price.bp,
      Paths.Price.eps,Column.R,Column.B,Column.f,Column.theta,Column.zeta,Column.v,Column.rho,Column.mu]
  obtain ⟨lo,theta,hr,hv⟩ := lim
  have height_eq : 1.25*q.height J W =
      (Column.R:ℝ)*q.mark W (usable R.graph J W) +
        (Paths.Price.ν:ℝ)*q.delta W (usable R.graph J W) := by
    rw [height,ite_eq_left wm,ite_eq_left (show q.active J ∧
      q.isolate J W from ⟨hj.2.1,(mem_filter.mp wi).2⟩),
      mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  rw [leafBill,ite_eq_left wm,markValue]
  linarith only [height_eq,lo,hr,nz,pos,q.mark_eq W (usable R.graph J W),
    mul_le_mul_of_nonneg_right theta pos,mul_le_mul_of_nonneg_right hr pos,
    mul_le_mul_of_nonneg_right hv nz]

theorem leaf_total (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    (∑ W ∈ q.isolates J, q.leafBill J W) + q.allMarks J +
      0.151*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
      ((Column.R:ℝ)-1)*((q.isolates J).card:ℝ) +
      1.986*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) + 1.25*q.endHeight J +
      0.258*(((q.isolates J \ q.marked J).card):ℝ) := by
  have first := sum_le_sum (s:=q.isolates J ∩ q.marked J) fun W hw => leaf_rebate hx hq hj hw
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_add_distrib,
    sum_const,nsmul_eq_mul,← mul_sum] at first
  have second (W) (hw : W ∈ q.marked J \ q.isolates J) :
      (Column.R:ℝ)*q.markValue J W = 1.25*q.height J W := by
    obtain ⟨wm,wi⟩ := mem_sdiff.mp hw
    have no : ¬(q.active J ∧ q.isolate J W) := fun h =>
      wi (mem_filter.mpr ⟨q.mark_terminal_base J wm,h.2⟩)
    rw [height,ite_eq_left wm,ite_eq_right no,add_zero,markValue,
      mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  have other := sum_congr rfl second
  rw [← mul_sum,← mul_sum] at other
  have off := sum_le_sum (s:=q.isolates J \ q.marked J) (g:=fun _ => (0.418:ℝ))
    fun W hw => (show q.leafBill J W ≤ 0.418 by rw [leafBill,ite_eq_right (mem_sdiff.mp hw).2])
  rw [sum_const,nsmul_eq_mul] at off
  rw [← sum_inter_add_sum_sdiff (q.isolates J) (q.marked J),allMarks,
    ← sum_inter_add_sum_sdiff (q.marked J) (q.isolates J),inter_comm (q.marked J),
    ← card_sdiff_add_card_inter (q.isolates J) (q.marked J),Nat.cast_add,endHeight]
  linarith only [first,other,off,mul_le_mul_of_nonneg_right missed_rates.2.1
    (Nat.cast_nonneg (α:=ℝ) (q.isolates J \ q.marked J).card)]

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem leaf_claim (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.claimants) :
    M.traceRate U ≤ ∑ W ∈ q.pendantSet H T J U, q.leafBill J W := by
  have hj := M.path.rel.1
  by_cases h : U ∈ M.simpleClaims
  · obtain ⟨W,hw⟩ := M.claim_has_pendant hu
    refine le_trans ?_ (single_le_sum (f:=q.leafBill J)
      (fun V _ => le_trans (by norm_num : (0:ℝ) ≤ 0.209) (leafBill_lower hx hq hj V)) hw)
    exact (mul_le_mul_of_nonneg_left (M.single_cap hx hq h) tariff_values.2.1).trans
      (missed_rates.1.trans (leafBill_lower hx hq hj W))
  have hd : U ∈ M.traceDoubles := mem_sdiff.mpr ⟨hu,h⟩
  have cost : M.traceDue U ≤
      ∑ W ∈ q.pendantSet H T J U, min (2*(Column.f:ℝ)) (q.bond q.F U W) := by
    refine le_trans (le_min (M.trace_cap hx hq hd) (M.trace_mass hx hq hd)) ?_
    exact MissBatch.clip_total (fun _ _ => q.bond_nn hx ..)
      (mul_nonneg (by norm_num) MissBatch.betaFacts.2.2.2.2.2.2.2.2)
  refine le_trans (mul_le_mul_of_nonneg_left cost tariff_values.2.1) ?_
  rw [mul_sum]
  exact sum_le_sum fun _ hw => leaf_clipped hx hq hj (M.claimant_sub hu) (q.pendantSet_sub hw)

theorem leaf_rates (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) ≤ (∑ W ∈ q.isolates J, q.leafBill J W) +
      0.418*(q.spare H J:ℝ) + 0.836*(((q.heavyClasses H J).card:ℝ)-1) +
      0.418*(q.cycles J:ℝ) := by
  have disj : (M.claimants : Set (Piece n)).PairwiseDisjoint (q.pendantSet H T J) :=
    fun _ _ _ _ ne => q.pendantSet_disjoint ne
  have sub : M.claimants.biUnion (q.pendantSet H T J) ⊆ q.isolates J := by
    intro W hw
    obtain ⟨U,_,hU⟩ := mem_biUnion.mp hw
    exact q.pendantSet_sub hU
  have claim : (∑ U ∈ M.claimants, M.traceRate U) ≤ ∑ W ∈ q.isolates J, q.leafBill J W := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun W _ _ =>
      le_trans (by norm_num : (0:ℝ) ≤ 0.209) (leafBill_lower hx hq M.path.rel.1 W))
    rw [sum_biUnion disj]
    exact sum_le_sum fun _ hu => M.leaf_claim hx hq hu
  have ht := q.classes_bound M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have hk := q.classes_positive M.path.rel.2.1 H
  have count := (Nat.cast_le (α:=ℝ)).mpr M.exception_count
  rw [Nat.cast_sum,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_sub hk] at count
  push_cast at count
  unfold spare
  push_cast
  linarith only [M.exceptional_bill hx hq,count,claim]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.leaf_rates
#print axioms Reservations.Bands.Region.Schedule.leaf_total
