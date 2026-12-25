import Reservations.PathNextReceipts

/-!
# §6.7. The exact threshold for a paired charge to be unpaid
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

theorem paired_le (k : ℕ) (z : ℝ) : paired k z ≤ duo z := by
  unfold paired
  split
  · exact le_rfl
  exact min_le_right _ _

theorem paired_small (k : ℕ) {z : ℝ} (hn : 0 ≤ z) (hf : z ≤ (Column.f:ℝ)) :
    paired k z ≤ (Paths.Price.bp:ℝ)*z := by
  obtain ⟨_,hb,_,ht,_,he,hf',_⟩ := betaFacts
  refine (paired_le k z).trans (max_le (mul_nonneg hb hn) ?_)
  have h₁ := mul_le_mul_of_nonneg_left (min_le_right (2*(Column.f:ℝ)) z) tariff_values.2.1
  linarith only [he,hf',h₁,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr ht)]

theorem paired_large {k : ℕ} {z m : ℝ} (hf : (Column.f:ℝ) < z)
    (hm : m ≤ 2*(eps:ℝ)) (h : min 1 z < m + paired k z) :
    (z₀:ℝ) < z ∧ k = 1 ∧ (eps:ℝ) < m ∧ (Paths.Price.bp:ℝ)*X₀ < m := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := cutFacts
  have h₇ := mul_le_mul_of_nonneg_left (min_le_left (2*(Column.f:ℝ)) z) tariff_values.2.1
  have h₈ := mul_le_mul_of_nonneg_left (min_le_right (2*(Column.f:ℝ)) z) tariff_values.2.1
  have h₉ := paired_le k z
  have h₁₀ : z < m + paired k z := by
    refine lt_of_not_ge fun h' => h.not_ge (le_min ?_ h')
    unfold duo at h₉
    rcases max_choice 0 ((1+Paths.Global.T)*min (2*(Column.f:ℝ)) z-((Column.R:ℝ)-1)) with e|e
    · rw [e] at h₉
      linarith only [h₉,h₀,h₁,hm,betaFacts.1]
    rw [e] at h₉
    linarith only [h₇,h₉,h₆,hm]
  have h₁₁ : 0 < duo z := by linarith only [h₂,hf,h₉,h₁₀,hm]
  have h₁₂ : z < m + ((1+Paths.Global.T)*min (2*(Column.f:ℝ)) z-((Column.R:ℝ)-1)) := by
    have ht := h₁₀.trans_le (add_le_add le_rfl h₉)
    unfold duo at ht h₁₁
    rw [max_eq_right ((lt_max_iff.mp h₁₁).resolve_left (lt_irrefl _)).le] at ht
    exact ht
  have hz : (z₀:ℝ) < z := by
    by_contra! he
    linarith only [h₁₂,hm,h₃,h₈,mul_le_mul_of_nonneg_left he rate_constants.2.2.2]
  have hk : k=1 := by
    by_contra ne
    have he : paired k z ≤ 2*(eps:ℝ) := by rw [paired,ite_eq_right ne]; exact min_le_left _ _
    linarith only [hz,h₀,h₁₀,hm,he]
  have h₁₃ := mul_le_mul_of_nonneg_left (min_le_left (2*(Column.f:ℝ)) z) rate_constants.2.2.2
  have h₁₄ := min_le_right (2*(Column.f:ℝ)) z
  exact ⟨hz,hk,by linarith only [h₁₂,h₁₃,h₁₄,h₄],by linarith only [h₁₂,h₁₃,h₁₄,h₅]⟩

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.paired_large
