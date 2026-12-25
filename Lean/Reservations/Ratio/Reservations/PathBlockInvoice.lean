import Reservations.PathChordPrices
import Reservations.PathBudget

/-!
# Section 6.4, local-price accounts on simple and inactive blocks

All charges are evaluated on the priced tree and the optimized covering
basis. Inactive unmarked blocks and every noncomplex block satisfy the
local-price estimate without drawing on any extra local allowances.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Reservations.Bands.Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Global BlockTrees
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}

theorem no_skip_inactive (q : Schedule R R.children) (B : q.BlockTrees) (hj : J ∈ q.cyclic)
    (ha : ¬q.active J) : q.skipSlots (B.heavy J) J = 0 := by
  have he : q.heavyPool J = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    obtain ⟨_,i,j,rfl,ho,_⟩ := mem_filter.mp (mem_inter.mp he).1
    exact ha ⟨_,mem_inter.mpr ⟨(q.block_mem.mp (mem_inter.mp he).2).2.1,ho⟩⟩
  unfold skipSlots
  rw [q.skipped_eq_omitted hj (B.basis _ (mem_filter.mp hj).1),poolOmitted,he]
  simp

theorem beyond_zero {T} (A : RegionalDirections B T)
    (G : Edges n) (hc : ¬q.complex J) : (A.blockBill G J).beyond = 0 := by
  rw [RegionalDirections.blockBill]
  split
  next hj =>
    simp [OrientedBlock.bill,HeavyDirections.beyond,HeavyDirections.pending,
      HeavyDirections.flat,HeavyDirections.assigned,HeavyDirections.rest,
      (A.blocks J hj).dirs.simple_empty hc]
  rfl

theorem block_beyond_inactive {T} (A : RegionalDirections B T)
    (G : Edges n) (ha : ¬q.active J) : (A.blockBill G J).beyond = 0 := by
  have he : J ∩ q.ordinary = ∅ := not_nonempty_iff_eq_empty.mp ha
  rw [RegionalDirections.blockBill]
  split
  · simp only [OrientedBlock.bill,he,sum_empty]
  rfl

theorem mark_free (q : Schedule R R.children) (hj : J ∈ q.cyclic) (hc : ¬q.complex J) :
    q.directBudget J = 0 := by rw [directBudget,q.simple_unmarked hj hc,sum_empty]

theorem direct_nonneg (q : Schedule R R.children) (hx : x ∈ subtourLP n)
    (hq : q.Full) (hj : J ∈ q.cyclic) : 0 ≤ q.directBudget J :=
  sum_nonneg fun _ hu => sum_nonneg fun _ hv =>
    q.marked_extra_nn hx hq (mem_sdiff.mp (q.marked_source hj hu hv)).1

theorem qe_nonneg : 0 ≤ qE := by
  exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Paths.Price.qE)

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def gross (J) := B.netCompletion J + 2*(Column.f:ℝ)*q.skipSlots (B.heavy J) J +
  (1+Paths.Global.T)*(A.blockBill G J).beyond +
  (Column.R:ℝ)*(∑ U ∈ q.marked J, q.mark U (usable R.graph J U)) +
  cs*((P.discounted J).card:ℝ)

def credits (q : Schedule R R.children) (J) :=
  (Column.R:ℝ)*rankCost q J + qE*q.hardLoss J + q.directBudget J

def openCost (J) := P.gross A G J - credits q J

theorem discount_simple (hs : S.Ordinary) (hj : J ∈ q.cyclic) (hc : ¬q.complex J) :
    P.discounted J = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro hd
  have hb := (mem_filter.mp hj).1
  have ha := (P.discount_local hs hb hd).2
  have ht := q.portion_forest ⟨P.search.sub,P.search.forest,P.search.complete⟩ hb
  have hf := B.fixed_on (show B.fixed ⊆ P.tree from subset_union_left.trans P.contains) hb
  have h := q.completion_rank hj ha (B.basis _ hb) ht hf
  have h' := (card_pos.mpr hd).trans_le (card_le_card (P.discount_in hb))
  unfold complex at hc
  omega

theorem inactive_paid (hs : S.Ordinary) (hx : x ∈ subtourLP n)
    (hj : J ∈ q.cyclic) (ha : ¬q.active J) (hm : q.marked J = ∅) :
    P.openCost A G J ≤ 0 := by
  have hd : P.discounted J = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
    ha (P.discount_local hs (mem_filter.mp hj).1 h).2
  have hR : 1 ≤ (Column.R:ℝ) := by exact_mod_cast (by decide +kernel : (1:ℚ) ≤ Column.R)
  have hh := mul_le_mul_of_nonneg_right hR
    (show 0 ≤ rankCost q J from Nat.cast_nonneg _)
  simp only [openCost,gross,credits,hd,block_beyond_inactive A G ha,card_empty,Nat.cast_zero,
    BlockTrees.netCompletion,ite_eq_right ha,q.no_skip_inactive B hj ha,hm,
    Finset.not_nonempty_empty,ite_false,sub_zero,directBudget,sum_empty,mul_zero,add_zero]
  linarith only [hh,mul_nonneg qe_nonneg (q.hard_nn hx J)]

theorem simple_paid (hs : S.Ordinary) (hx : x ∈ subtourLP n)
    (hj : J ∈ q.cyclic) (hc : ¬q.complex J) : P.openCost A G J ≤ 0 := by
  have hm := q.simple_unmarked hj hc
  by_cases ha : q.active J
  · simp only [openCost,gross,credits,P.discount_simple hs hj hc,beyond_zero A G hc,
      BlockTrees.netCompletion,ite_eq_left ha,BlockTrees.remainingRank,BlockTrees.completionCap,
      q.simple_skip B hj ha hc,q.simple_same B hj ha hc,hm,directBudget,sdiff_self,
      card_empty,Nat.cast_zero,sum_empty,mul_zero,add_zero]
    simp only [show (⊥ : Labels q.final.card) = ∅ from rfl,card_empty,Nat.cast_zero,sum_empty,sub_zero]
    exact sub_nonpos.mpr (add_nonneg (mul_nonneg r_pos.le (Nat.cast_nonneg _))
      (mul_nonneg qe_nonneg (q.hard_nn hx J)))
  exact P.inactive_paid A G hs hx hj ha hm

end PriceRun
end Reservations.Bands.Region.Schedule
