import Reservations.PathAdvanceStarRank

/-!
# Paying unmarked pendants from the equal-rank forest

Select the largest ordinary bond once for each unmarked isolate.
The clipped payment and the base allowance together pay any
assigned missed edges there.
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

def cappedLeaf (q : Schedule R R.children) (J : Finset (Piece n))
    (p : Piece n → Piece n) (W : Piece n) : ℝ :=
  if W ∈ q.marked J then q.leafBill J W else 0.209 + starBill (q.bond q.F (p W) W)

theorem capped_lower (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (p : Piece n → Piece n) (W) : 0.209 ≤ q.cappedLeaf J p W := by
  unfold cappedLeaf
  split
  · exact leafBill_lower hx hq hj W
  exact le_add_of_nonneg_right (le_min (by norm_num) (le_min zero_le_one (q.bond_nn hx ..)))

theorem capped_clipped (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (p : Piece n → Piece n) (top : ∀ W, ∀ U ∈ J ∩ q.ordinary, q.bond q.F U W ≤ q.bond q.F (p W) W)
    (hu : U ∈ J ∩ q.ordinary) (wi : W ∈ q.isolates J) :
    (1+Paths.Global.T)*min (2*(Column.f:ℝ)) (q.bond q.F U W) ≤ q.cappedLeaf J p W := by
  unfold cappedLeaf
  split
  · exact leaf_clipped hx hq hj hu wi
  rw [← sub_le_iff_le_add']
  have face := mul_le_mul_of_nonneg_left
    (min_le_left (2*(Column.f:ℝ)) (q.bond q.F U W)) tariff_values.2.1
  have h := missed_rates.1
  unfold untestedRate at h
  refine le_min (by linarith only [face,h]) (le_min (by linarith only [face,h]) ?_)
  have u : 0 ≤ Paths.Global.T ∧ Paths.Global.T*(2*(Column.f:ℝ)) ≤ 0.209 := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.zeta,Column.v,Column.rho,Column.mu,Column.f]
  linarith only [u.2,mul_le_mul_of_nonneg_left
    (min_le_left (2*(Column.f:ℝ)) (q.bond q.F U W)) u.1,
    (min_le_right (2*(Column.f:ℝ)) (q.bond q.F U W)).trans (top W U hu)]

theorem capped_total (q : Schedule R R.children) (J : Finset (Piece n)) (p : Piece n → Piece n) :
    (∑ W ∈ q.isolates J, q.cappedLeaf J p W) +
      0.209*(((q.isolates J \ q.marked J).card):ℝ) =
    (∑ W ∈ q.isolates J, q.leafBill J W) +
      (∑ W ∈ q.isolates J \ q.marked J, starBill (q.bond q.F (p W) W)) := by
  have same := sum_congr (s₁:=q.isolates J ∩ q.marked J) rfl
    (fun W hw => (show q.cappedLeaf J p W = q.leafBill J W from ite_eq_left (mem_inter.mp hw).2))
  have other := sum_congr (s₁:=q.isolates J \ q.marked J) rfl
    (fun W hw => (show q.cappedLeaf J p W + 0.209 =
      q.leafBill J W + starBill (q.bond q.F (p W) W) by
        rw [cappedLeaf,ite_eq_right (mem_sdiff.mp hw).2,leafBill,ite_eq_right (mem_sdiff.mp hw).2]
        ring))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_add_distrib] at other
  rw [← sum_inter_add_sum_sdiff (q.isolates J) (q.marked J),
    ← sum_inter_add_sum_sdiff (q.isolates J) (q.marked J)]
  linarith only [same,other]

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem capped_claim (hx : x ∈ subtourLP n) (hq : q.Full)
    (p : Piece n → Piece n) (top : ∀ W, ∀ U ∈ J ∩ q.ordinary, q.bond q.F U W ≤ q.bond q.F (p W) W)
    (hu : U ∈ M.claimants) :
    M.traceRate U ≤ ∑ W ∈ q.pendantSet H T J U, q.cappedLeaf J p W := by
  have hj := M.path.rel.1
  by_cases h : U ∈ M.simpleClaims
  · obtain ⟨W,hw⟩ := M.claim_has_pendant hu
    refine le_trans ?_ (single_le_sum (f:=q.cappedLeaf J p)
      (fun V _ => le_trans (by norm_num : (0:ℝ) ≤ 0.209) (capped_lower hx hq hj p V)) hw)
    exact (mul_le_mul_of_nonneg_left (M.single_cap hx hq h) tariff_values.2.1).trans
      (missed_rates.1.trans (capped_lower hx hq hj p W))
  have hd : U ∈ M.traceDoubles := mem_sdiff.mpr ⟨hu,h⟩
  have cost : M.traceDue U ≤
      ∑ W ∈ q.pendantSet H T J U, min (2*(Column.f:ℝ)) (q.bond q.F U W) := by
    refine le_trans (le_min (M.trace_cap hx hq hd) (M.trace_mass hx hq hd)) ?_
    exact MissBatch.clip_total (fun _ _ => q.bond_nn hx ..)
      (mul_nonneg (by norm_num) MissBatch.betaFacts.2.2.2.2.2.2.2.2)
  refine le_trans (mul_le_mul_of_nonneg_left cost tariff_values.2.1) ?_
  rw [mul_sum]
  exact sum_le_sum fun _ hw => capped_clipped hx hq hj p top (M.claimant_sub hu) (q.pendantSet_sub hw)

theorem capped_rates (hx : x ∈ subtourLP n) (hq : q.Full)
    (p : Piece n → Piece n) (top : ∀ W, ∀ U ∈ J ∩ q.ordinary, q.bond q.F U W ≤ q.bond q.F (p W) W) :
    (∑ U ∈ M.owners, M.rate U) ≤ (∑ W ∈ q.isolates J, q.cappedLeaf J p W) +
      0.418*(q.spare H J:ℝ) + 0.836*(((q.heavyClasses H J).card:ℝ)-1) +
      0.418*(q.cycles J:ℝ) := by
  have disj : (M.claimants : Set (Piece n)).PairwiseDisjoint (q.pendantSet H T J) :=
    fun _ _ _ _ ne => q.pendantSet_disjoint ne
  have sub : M.claimants.biUnion (q.pendantSet H T J) ⊆ q.isolates J := by
    intro W hw
    obtain ⟨U,_,hU⟩ := mem_biUnion.mp hw
    exact q.pendantSet_sub hU
  have claim : (∑ U ∈ M.claimants, M.traceRate U) ≤ ∑ W ∈ q.isolates J, q.cappedLeaf J p W := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun W _ _ =>
      le_trans (by norm_num : (0:ℝ) ≤ 0.209) (capped_lower hx hq M.path.rel.1 p W))
    rw [sum_biUnion disj]
    exact sum_le_sum fun _ hu => M.capped_claim hx hq p top hu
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
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.capped_rates
#print axioms Reservations.Bands.Region.Schedule.capped_total
