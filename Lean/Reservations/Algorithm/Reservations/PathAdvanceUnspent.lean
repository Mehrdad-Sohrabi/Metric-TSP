import Reservations.PathAdvanceReceipt

/-!
# The exact deficit of each double owner

Retain the slack on the original double bills before assigning the
remaining charges to exceptional leaves. Each such leaf has a different
owner and is that owner's sole stake.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
open Paths.Price (eps z₀)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {W U : Piece n}
  {H T : Labels q.final.card}

namespace MissBatch
variable (M : q.MissBatch H T J)

def claimant (W : Piece n) := if h : ∃ U, M.Pressed U W then h.choose else W

theorem claimant_pressed (hx : x ∈ subtourLP n) (hw : W ∈ M.claims) :
    M.Pressed (M.claimant W) W := by
  have h := M.pressured_of_claim hx hw
  rw [claimant,dite_eq_left h]
  exact h.choose_spec

def unspent (U : Piece n) :=
  ((q.stake H T J U).card:ℝ)*((Column.R:ℝ)-1) +
    (∑ W ∈ q.isolates J, M.doubleFee U W) - M.rate U

def leftAt (W) := M.demand W - q.bond q.F (M.claimant W) W - M.unspent (M.claimant W)

theorem leftAt_eq (hx : x ∈ subtourLP n) (hw : W ∈ M.claims) :
    M.leftAt W = M.receipts W + M.rate (M.claimant W) -
      ((Column.R:ℝ)-1) - q.bond q.F (M.claimant W) W := by
  have p := M.claimant_pressed hx hw
  have eq : (∑ Z ∈ q.isolates J, M.doubleFee (M.claimant W) Z) = M.doubleFee (M.claimant W) W := by
    rw [sum_eq_single_of_mem W p.terminal]
    intro Z _ ne
    exact ite_eq_right (by rw [p.sole];exact ne ∘ mem_singleton.mp)
  rw [leftAt,M.paired_demand p.host p.owns,unspent,eq,doubleFee,ite_eq_left p.owns,p.sole,
    card_singleton,Nat.cast_one]
  ring

theorem unspent_le (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ W ∈ M.claims, M.unspent (M.claimant W)) ≤ ∑ U ∈ M.doubles, M.unspent U := by
  have inj : Set.InjOn M.claimant M.claims := by
    intro W hw Y hy h
    have eq := (M.claimant_pressed hx hw).sole
    rw [h,(M.claimant_pressed hx hy).sole] at eq
    exact (singleton_inj.mp eq).symm
  have sub : M.claims.image M.claimant ⊆ M.doubles := by
    intro U hu
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hu
    exact (M.claimant_pressed hx hy).host
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg sub fun U hu _ => sub_nonneg.mpr (M.double_bill hx hq hu)

theorem exact_demand {B : q.BlockTrees} (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ W ∈ q.isolates J, M.demand W) ≤ B.completionCap J +
      (∑ W ∈ q.isolates J, unitVa x W) + (∑ W ∈ M.claims, M.leftAt W) +
      ∑ U ∈ M.doubles, M.unspent U := by
  have go (W) (hw : W ∈ q.isolates J) : ∃ U ∈ J ∩ q.ordinary,
      M.demand W ≤ min 1 (q.bond q.F U W) + unitVa x W +
        (if M.short W then M.leftAt W + M.unspent (M.claimant W) else 0) := by
    by_cases hs : M.short W
    · have p := M.claimant_pressed hx (mem_filter.mpr ⟨hw,hs⟩)
      refine ⟨_,p.regular,?_⟩
      have hv := (p.short_bounds hx hs).1 _ p.regular
      have hn := q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.g.rel.1).1
        (mem_sdiff.mp (mem_filter.mp hw).1).1)
      rw [ite_eq_left hs,min_eq_right (hv.le.trans (by norm_num)),leftAt]
      linarith only [hn]
    rw [ite_eq_right hs]
    unfold short at hs
    push Not at hs
    simpa only [add_zero] using hs
  choose! p hp hh using go
  have h := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_add_distrib,← claims,← add_assoc] at h
  exact h.trans (add_le_add (add_le_add (add_le_add
    (capped_stars hx M.path.g.rel.1 p hp Subset.rfl) le_rfl) le_rfl) (M.unspent_le hx hq))

theorem exact_rates {B : q.BlockTrees} (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) ≤ ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) +
      M.freeLoss + q.bridgeCreditAt J + B.completionCap J + ∑ W ∈ M.claims, M.leftAt W := by
  have h := M.exact_demand (B:=B) hx hq
  simp only [unspent,demand,receipts,sum_sub_distrib,sum_add_distrib,← sum_mul] at h
  rw [sum_comm (s:=q.isolates J) (t:=M.doubles),sum_comm (s:=q.isolates J) (t:=M.singles)] at h
  have hs := M.single_refund hx hq
  simp only [singleFees] at hs
  have h₀ : (∑ U ∈ M.doubles, ((q.stake H T J U).card:ℝ)) + (M.singles.card:ℝ)
      ≤ (q.isolates J).card := by exact_mod_cast M.charge_count
  have he := mul_le_mul_of_nonneg_right h₀ betaFacts.2.2.2.2.2.2.2.1
  rw [← sum_sdiff M.single_sub,← doubles]
  linarith only [h,hs,he]

end MissBatch

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem exact_leaves (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) :
    P.localGap A G J ≤ ∑ W ∈ M.claims, M.leftAt W := by
  linarith only [P.actual_net A G M hx hq hs hsat hm,M.exact_rates (B:=B) hx hq,
    mul_nonneg qe_nonneg (q.hard_nn hx J),mul_nonneg MissBatch.rate_constants.2.2.2 (M.free_nn hx)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.exact_leaves
