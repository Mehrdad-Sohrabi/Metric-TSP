import Reservations.PathRows

/-!
# Distribution of excess terminals among selected images
Every nontrivial heavy class contributes its number of terminals
beyond two. Changing height can merge the images but leaves the
total unchanged.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical
set_option maxHeartbeats 1800000
variable {V : Type*} [DecidableEq V] {H T : SimpleGraph V} {J U W : Finset V}

theorem sum_inside_nested (h : H ≤ T) (hs : U ⊆ W) (J : Finset V) (f : Finset V → ℤ) :
    (∑ K ∈ selected T J U, ∑ C ∈ inside H J W K, f C) =
      ∑ C ∈ selected H J W, f C := by
  rw [← sum_inside h J W f]
  symm
  have hh : selected T J W ⊆ selected T J U := by
    intro K hk
    obtain ⟨hc,hn⟩ := mem_selected.mp hk
    exact mem_selected.mpr ⟨hc,hn.mono (sdiff_subset_sdiff Subset.rfl hs)⟩
  refine sum_subset hh (fun K hk hn => sum_eq_zero (fun C hc => ?_))
  obtain ⟨hc,hc'⟩ := mem_filter.mp hc
  exact (hn (mem_selected.mpr ⟨(mem_selected.mp hk).1,
    (mem_selected.mp hc).2.mono (sdiff_subset_sdiff hc' Subset.rfl)⟩)).elim

end Reservations.Bands.Residual

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 1700000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H T : Labels q.final.card} {J : Finset (Piece n)}

def extraAt (H : Labels q.final.card) (J K : Finset (Piece n)) :=
  ∑ C ∈ inside (q.indexed H) J (q.terminals J) K, (((C ∩ q.terminals J).card:ℤ)-2)

theorem extraAt_nn (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : 2 ≤ (q.terminals J).card) (K) : 0 ≤ q.extraAt H J K := by
  refine sum_nonneg fun C hC => ?_
  obtain ⟨hc,hs⟩ := mem_selected.mp (mem_filter.mp hC).1
  have h := selected_exits (mem_filter.mp hj).2.core_biconnected
    (q.ordinary_kept hj hh) hc (q.terminal_sub J) ht hs
  omega

theorem sum_extraAt (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (hs : H ⊆ T)
    (t : ℝ) :
    (∑ K ∈ Residual.selected (q.indexed T) J (q.uncounted J t), q.extraAt H J K) = q.spare H J := by
  have hw := selected_terms (q.indexed H) (q.terminal_sub J)
  rw [q.unabsorbed_eq hj hh Subset.rfl,
    inter_eq_left.mpr (show q.isolates J ⊆ q.terminals J from filter_subset _ _)] at hw
  have h₁ : (∑ C ∈ q.heavyClasses H J, ((C ∩ q.terminals J).card:ℤ)) +
      ((q.isolates J).card:ℤ) = (q.terminals J).card := by
    unfold heavyClasses
    exact_mod_cast hw
  unfold extraAt
  rw [sum_inside_nested (q.indexed_mono hs)
    (show q.uncounted J t ⊆ q.terminals J from sdiff_subset) J
    (fun C => ((C ∩ q.terminals J).card:ℤ)-2),sum_sub_distrib,sum_const,nsmul_eq_mul,spare]
  unfold heavyClasses at h₁ ⊢
  linarith only [h₁]

end Reservations.Bands.Region.Schedule
