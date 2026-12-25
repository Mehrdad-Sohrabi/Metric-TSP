import Reservations.CloudKruskalTotals

/-! # Joint accounting for skipped representatives and middle vertices -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}

namespace RimSelection
variable (L : q.RimSelection J T)

theorem freed_losses (hj : q.relevant J) (f : Piece n → ℝ)
    (cap : ∀ U ∈ (q.circuit J).interior, f U ≤ q.loss U)
    (middle_free : ∀ A ∈ q.strings J, A ⊆ (q.circuit J).interior →
      ∀ U ∈ A, 0 < f U → U ∈ q.stringOrdEnds J A)
    (end_free : ∀ A ∈ q.strings J, A ⊆ (q.circuit J).interior →
      L.pick A ∈ (L.E \ F) ∪ L.fixed → f (L.source A) ≤ 0) :
    (∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e) + (∑ e ∈ L.E, L.activeMiddle e) ≤
      ∑ U ∈ (q.circuit J).interior, (q.loss U - f U) := by
  let K := (L.E \ F) ∪ L.fixed
  have sub : K ⊆ L.E := union_subset sdiff_subset inter_subset_left
  have eq : K ∩ (q.circuit J).pool =
      (L.E ∩ (q.circuit J).pool).filter (· ∈ K) := by
    ext e
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  unfold activeM activeMiddle
  rw [sum_ite_mem,sum_ite_mem,eq,sum_filter,← sum_add_distrib,← L.active_sum hj]
  refine sum_le_sum fun e hle => ?_
  obtain ⟨he,hc⟩ := mem_inter.mp hle
  have ha := L.string_mem hj he
  have inside := L.active_string hj he hc
  have se := end_sub q J (L.string e)
  have nn (U) (hu : U ∈ q.stringOrdEnds J (L.string e)) :
      0 ≤ q.loss U - f U := sub_nonneg.mpr (cap U (inside (se hu)))
  rw [← sum_sdiff se (f:=fun U => q.loss U - f U),add_comm (∑ _ ∈ _ \ _, _)]
  refine add_le_add ?_ (sum_le_sum fun U hu => ?_)
  · by_cases paid : e ∈ K
    · rw [ite_eq_left paid,M,← L.largest _ ha]
      have free := end_free _ ha inside (by rw [L.pick_string hj he];exact paid)
      exact le_trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right free))
        (single_le_sum nn (L.endpoint _ ha))
    rw [ite_eq_right paid]
    exact sum_nonneg nn
  obtain ⟨hm,ne⟩ := mem_sdiff.mp hu
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right
    (le_of_not_gt fun pos => ne (middle_free _ ha inside U hm pos)))

end RimSelection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimSelection.freed_losses
