import Reservations.PathNextMany

/-!
# §6.7. A quantitative bound on the remaining pendant payment
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace MissBatch
open Paths.Price (eps z₀ X₀)
variable (M : q.MissBatch H T J)

def claims := (q.isolates J).filter M.short

theorem claim_at (hx : x ∈ subtourLP n) (hw : W ∈ M.claims) :
    ∃ U ∈ M.doubles, q.stake H T J U = {W} ∧ q.PendingLeaf H T J U W := by
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  obtain ⟨U,h⟩ := M.pressured hx hw (M.short_unmet hx hw hs)
  exact ⟨U,h.host,h.sole,h.pending hx hs⟩

theorem claims_le (hx : x ∈ subtourLP n) : M.claims.card ≤ M.doubles.card := by
  choose! p hp hm _ using fun W hw => M.claim_at (W:=W) hx hw
  have inj : Set.InjOn p M.claims := by
    intro V hv W hw h
    have eq := hm V hv
    rw [h,hm W hw] at eq
    exact (singleton_inj.mp eq).symm
  exact card_le_card_of_injOn p hp inj

theorem clipped_demand {B : q.BlockTrees} (hx : x ∈ subtourLP n) :
    (∑ W ∈ q.isolates J, M.demand W) ≤ B.completionCap J +
      (∑ W ∈ q.isolates J, unitVa x W) + (M.claims.card:ℝ)*0.019071 := by
  have go (W) (hw : W ∈ q.isolates J) : ∃ U ∈ J ∩ q.ordinary,
      M.demand W ≤ min 1 (q.bond q.F U W) + unitVa x W + (if M.short W then 0.019071 else 0) := by
    by_cases hs : M.short W
    · obtain ⟨U,h⟩ := M.pressured hx hw (M.short_unmet hx hw hs)
      refine ⟨U,h.regular,?_⟩
      have hv := (h.short_bounds hx hs).1 U h.regular
      have hn := q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp M.path.g.rel.1).1
        (mem_sdiff.mp (mem_filter.mp hw).1).1)
      rw [ite_eq_left hs,min_eq_right (hv.le.trans (by norm_num))]
      linarith only [h.tight_charge.2.1,hn]
    rw [ite_eq_right hs]
    unfold short at hs
    push Not at hs
    simpa only [add_zero] using hs
  choose! p hp hh using go
  have h₁ := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h₁
  exact h₁.trans (add_le_add (add_le_add (capped_stars hx M.path.g.rel.1 p hp Subset.rfl)
    le_rfl) le_rfl)

theorem allocated (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.owners, M.rate U) + (∑ W ∈ q.isolates J, unitVa x W) ≤
      ((∑ U ∈ M.doubles, ((q.stake H T J U).card:ℝ)) + M.singles.card)*((Column.R:ℝ)-1) +
      M.freeLoss + q.bridgeCreditAt J + ∑ W ∈ q.isolates J, M.demand W := by
  have h := sum_le_sum (s:=M.doubles) fun _ hu => M.double_bill hx hq hu
  rw [sum_add_distrib,← sum_mul,sum_comm (s:=M.doubles) (t:=q.isolates J)] at h
  have hs := M.single_refund hx hq
  simp only [singleFees] at hs
  rw [sum_comm (s:=M.singles) (t:=q.isolates J)] at hs
  rw [← sum_sdiff M.single_sub,← doubles]
  simp only [demand,receipts,sum_add_distrib]
  linarith only [h,hs]

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.clipped_demand
