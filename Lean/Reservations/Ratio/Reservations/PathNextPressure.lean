import Reservations.PathNextLargeCharge

/-!
# §6.7. Only a large shared isolate bond can still require a move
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

structure Pressed (U W : Piece n) : Prop where
  host : U ∈ M.doubles
  terminal : W ∈ q.isolates J
  sole : q.stake H T J U = {W}
  large : (z₀:ℝ) < q.bond q.F U W
  two : (M.senders W).card = 2
  mass : (X₀:ℝ) < M.externalMass W

theorem large_paired (hx : x ∈ subtourLP n) (h : M.unmet W)
    (hu : U ∈ M.doubles) (hw : W ∈ q.stake H T J U) :
    (Column.f:ℝ) < q.bond q.F U W := by
  by_contra! hs
  have hw' := (mem_filter.mp hw).1
  have h₂ : ((M.senders W).card:ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card (M.senders_foreign hu hw)).trans (M.foreign_le hw')
  obtain ⟨V,hv,hz⟩ := exists_max_image (J ∩ q.ordinary)
    (fun V => q.bond q.F V W) M.path.g.rel.2.1
  have hn := q.bond_nn hx q.F V W
  have hu' := M.sub (M.double_sub hu)
  have he := h V hv
  rw [M.paired_demand hu hw] at he
  have h₀ := paired_small (q.stake H T J U).card (q.bond_nn hx ..) hs
  have h₁ := (M.receipts_cap hw').1.trans (mul_le_mul_of_nonneg_right h₂ betaFacts.1)
  have h₃ := (M.receipts_peak hw' hz).trans
    (mul_le_mul_of_nonneg_right h₂ (mul_nonneg betaFacts.2.1 hn))
  have h₄ := mul_le_mul_of_nonneg_right betaFacts.2.2.1 hn
  obtain ⟨h₅,h₆,_⟩ := cutFacts
  have h₇ := mul_le_mul_of_nonneg_left (hz _ hu') betaFacts.2.1
  have h₈ := mul_le_mul_of_nonneg_left hs betaFacts.2.1
  obtain ⟨_,_,_,_,_,h₉,_⟩ := betaFacts
  exact he.not_ge (le_min (by linarith only [h₀,h₁,h₅,h₆,h₈,h₉,betaFacts.1])
    (by linarith only [h₀,h₃,h₄,h₇]))

theorem pressured (hx : x ∈ subtourLP n) (hw : W ∈ q.isolates J) (h : M.unmet W) :
    ∃ U, M.Pressed U W := by
  obtain ⟨U,hu,hw'⟩ := M.unmet_pair hx hw h
  have he := h U (M.sub (M.double_sub hu))
  rw [M.paired_demand hu hw'] at he
  obtain ⟨hc,hm⟩ := M.receipts_cap hw
  have h₂ := (card_le_card (M.senders_foreign hu hw')).trans (M.foreign_le hw)
  have h₂' : ((M.senders W).card:ℝ) ≤ 2 := by exact_mod_cast h₂
  obtain ⟨hz,hk,hb,hx'⟩ := paired_large (M.large_paired hx h hu hw')
    (hc.trans (mul_le_mul_of_nonneg_right h₂' betaFacts.1)) he
  refine ⟨U,hu,hw,?_,hz,?_,?_⟩
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw') (by rw [card_singleton,hk])).symm
  · by_contra hh
    have h₁ : ((M.senders W).card:ℝ) ≤ 1 :=
      by exact_mod_cast (show (M.senders W).card ≤ 1 by omega)
    linarith only [hb,hc,mul_le_mul_of_nonneg_right h₁ betaFacts.1]
  by_contra! low
  exact hx'.not_ge (hm.trans (mul_le_mul_of_nonneg_left low betaFacts.2.1))

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.pressured
