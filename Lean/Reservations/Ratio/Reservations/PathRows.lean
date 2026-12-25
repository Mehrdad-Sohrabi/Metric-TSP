import Reservations.PathParameters

/-!
# Reindexing counted terminals and the two direct ranks at each height
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
open Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}

def countedIsolates (J : Finset (Piece n)) (t : ℝ) := q.isolates J ∩ q.counted J t
def uncountedHeavy (J : Finset (Piece n)) (t : ℝ) := q.uncounted J t \ q.isolates J
def spare (H : Labels q.final.card) (J : Finset (Piece n)) :=
  ((q.terminals J).card:ℤ)-(q.isolates J).card-2*(q.heavyClasses H J).card

theorem spare_nn (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : 2 ≤ (q.terminals J).card) : 0 ≤ q.spare H J := by
  have h := q.classes_bound hj hh ht
  rw [spare]
  omega

theorem split_isolates (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    (unabsorbed (q.indexed H) J (q.uncounted J t)).card+(q.countedIsolates J t).card =
      (q.isolates J).card := by
  have he : q.isolates J ∩ q.uncounted J t = q.isolates J \ q.counted J t := by
    ext u
    rw [mem_inter,mem_sdiff,uncounted_iff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(mem_filter.mp h.1).1,h.2⟩⟩
  rw [q.unabsorbed_eq hj hh (show q.uncounted J t ⊆ q.terminals J from sdiff_subset),he,countedIsolates,card_sdiff_add_card_inter]

theorem split_ordinary (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    ((q.uncounted J t).card:ℤ)-(unabsorbed (q.indexed H) J (q.uncounted J t)).card =
      (q.uncountedHeavy J t).card := by
  rw [q.unabsorbed_eq hj hh (show q.uncounted J t ⊆ q.terminals J from sdiff_subset),inter_comm,uncountedHeavy]
  have h := card_sdiff_add_card_inter (q.uncounted J t) (q.isolates J)
  omega

theorem selected_count (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    (Residual.selected (q.indexed H) J (q.uncounted J t)).card =
      (q.countedIsolates J t).card+(q.heavyClasses H J).card := by
  have hh' := selected_card (q.uncounted_sub J t) (Orientation.initial_simple hh t)
  rw [q.component_count hj hh] at hh'
  have hs := q.split_isolates hj hh t
  omega

theorem uncounted_total (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    ((q.uncounted J t).card:ℤ) = ((q.isolates J).card:ℤ)-(q.countedIsolates J t).card+
      (q.uncountedHeavy J t).card := by
  have h₁ := q.split_isolates hj hh t
  have h₂ := q.split_ordinary hj hh t
  omega

theorem counted_total (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    count (q.marked J) (q.height J) t =
      (((q.countedIsolates J t).card:ℤ)+q.spare H J+2*(q.heavyClasses H J).card-
        (q.uncountedHeavy J t).card:ℤ) := by
  have h₁ := q.uncounted_total hj hh t
  have h₂ : (q.uncounted J t).card+(q.counted J t).card = (q.terminals J).card :=
    card_sdiff_add_card_eq_card (q.counted_sub J t)
  have h₃ : ((q.counted J t).card:ℤ) =
      ((q.countedIsolates J t).card:ℤ)+q.spare H J+2*(q.heavyClasses H J).card-
        (q.uncountedHeavy J t).card := by unfold spare; omega
  rw [← h₃]; push_cast; rfl

end Reservations.Bands.Region.Schedule
