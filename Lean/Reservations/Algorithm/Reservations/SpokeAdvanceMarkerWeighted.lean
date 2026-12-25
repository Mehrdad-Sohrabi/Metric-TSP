import Reservations.SpokeAdvanceMarkerExclusive
import Reservations.SpokeAdvanceMarkerWeight
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Price-weighted count, with a factor of two on disjoint insertions only. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
open Finset Classical
set_option maxHeartbeats 730000
variable {ι α β : Type*} [LinearOrder ι] [DecidableEq α]
  {S : Finset ι} {path : ι → Finset α} {side : ι → α → β}

theorem refined_weighted (C : Colors S path side) (w : ι → ℝ) (positive : ∀ i ∈ S, 0 ≤ w i)
    (equal : ∀ i ∈ S, ∀ j ∈ S, ∀ e ∈ path i, e ∈ path j → w i = w j) :
    ∃ A ⊆ S, (∀ i ∈ A, Adds path S i) ∧ (∑ i ∈ S, w i) ≤ ∑ i ∈ A, (units path S i:ℝ)*w i := by
  let A := S.filter (Adds path S)
  have sub : A ⊆ S := filter_subset _ _
  refine ⟨A,sub,fun _ hi => (mem_filter.mp hi).2,?_⟩
  let V := S.image w
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=V) (g:=w) (fun i hi => mem_image_of_mem _ hi),
    ← sum_fiberwise_of_maps_to (s:=A) (t:=V) (g:=w) (fun i hi => mem_image_of_mem _ (sub hi))]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨i,hi,wx⟩ := mem_image.mp hx
  have pos : 0 ≤ x := wx ▸ positive _ hi
  let Q := S.filter fun j => w j = x
  have incl : Q ⊆ S := filter_subset _ _
  have Z : Colors Q path side :=
    ⟨fun _ hj => C.both _ (incl hj),fun _ hj _ hk => C.constant _ (incl hj) _ (incl hk)⟩
  obtain ⟨B,inB,added,size⟩ := refined Z
  have inside : B ⊆ A.filter (fun j => w j = x) := by
    intro j hj
    obtain ⟨mem,level⟩ := mem_filter.mp (inB hj)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem,?_⟩,level⟩
    obtain ⟨e,he,no⟩ := added j hj
    refine ⟨e,he,?_⟩
    intro k hk lt shared
    have eq := equal k hk j mem e shared he
    exact no k (mem_filter.mpr ⟨hk,eq.trans level⟩) lt shared
  have same : ∀ j ∈ B, units path Q j = units path S j := by
    intro j hj
    obtain ⟨mem,level⟩ := mem_filter.mp (inB hj)
    have eq : Exclusive path Q j ↔ Exclusive path S j := by
      refine ⟨?_,fun h e he k hk => h e he k (incl hk)⟩
      intro h e he k hk lt shared
      have level' := (equal k hk j mem e shared he).trans level
      exact h e he k (mem_filter.mpr ⟨hk,level'⟩) lt shared
    simp only [units,eq]
  have count : (Q.card:ℝ) ≤ ∑ j ∈ B, (units path Q j:ℝ) := by
    exact_mod_cast size
  calc
    _ = (Q.card:ℝ) * x := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun _ hj => (mem_filter.mp hj).2
    _ ≤ (∑ j ∈ B, (units path Q j:ℝ)) * x := mul_le_mul_of_nonneg_right count pos
    _ = ∑ j ∈ B, (units path S j:ℝ)*w j := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [same j hj,(mem_filter.mp (inB hj)).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inside fun j hj _ =>
      mul_nonneg (Nat.cast_nonneg _) (positive j (sub (mem_filter.mp hj).1))

end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.refined_weighted
