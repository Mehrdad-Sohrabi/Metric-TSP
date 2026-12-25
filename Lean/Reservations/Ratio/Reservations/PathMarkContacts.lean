import Reservations.PathMarkParity

/-!
# One unmarked terminal
Every string has distinct terminal ends. At least one end is marked
when at most one terminal is unmarked, so counting its neighbours
bounds the number of strings.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J A : Finset (Piece n)} {U V W : Piece n}

theorem marked_contact (hj : q.relevant J)
    (hm : (q.terminals J).card ≤ (q.marked J).card + 1)
    (ha : A ∈ q.strings J) : ∃ U ∈ A, U ∈ (q.marked J).biUnion (usable R.graph J) := by
  obtain ⟨p,r,hne,he⟩ := q.string_ends hj.1 (q.relevant_two hj) ha
  have hp : p ∈ q.ends J A := he.symm ▸ mem_insert_self _ _
  have hr : r ∈ q.ends J A := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hp₁,hp₂,hp₃⟩ := directed_mem.mp hp
  obtain ⟨hr₁,hr₂,hr₃⟩ := directed_mem.mp hr
  by_cases h : p.2 ∈ q.marked J
  · exact ⟨p.1,hp₁,mem_biUnion.mpr ⟨p.2,h,
      mem_usable.mpr ⟨(mem_inter.mp (component_sub ha hp₁)).1,hp₃.symm⟩⟩⟩
  have h' : r.2 ∈ q.marked J := by
    by_contra h'
    have hh := card_sdiff_add_card_eq_card (q.mark_terminal_base J)
    exact hne (card_le_one.mp (show (q.terminals J \ q.marked J).card ≤ 1 by omega)
      _ (mem_sdiff.mpr ⟨hp₂,h⟩) _ (mem_sdiff.mpr ⟨hr₂,h'⟩))
  exact ⟨r.1,hr₁,mem_biUnion.mpr ⟨r.2,h',
    mem_usable.mpr ⟨(mem_inter.mp (component_sub ha hr₁)).1,hr₃.symm⟩⟩⟩

theorem marked_string_bound (hj : q.relevant J)
    (hm : (q.terminals J).card ≤ (q.marked J).card + 1) :
    (q.strings J).card ≤ 3*(q.marked J).card := by
  choose! f hf h using fun A (ha : A ∈ q.strings J) => q.marked_contact hj hm ha
  have hi : Set.InjOn f (q.strings J) := by
    intro A ha B hb eq
    exact (component_eq ha (hf A ha)).trans (by rw [eq,← component_eq hb (hf B hb)])
  rw [← card_image_of_injOn hi]
  refine le_trans (card_le_card (image_subset_iff.mpr h)) (card_biUnion_le.trans ?_)
  refine le_of_eq ((sum_congr rfl (g:=fun _ => (3:ℕ)) (fun _ hv =>
    (mem_filter.mp hv).2.2.2.1)).trans ?_)
  simp [mul_comm]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.marked_string_bound
