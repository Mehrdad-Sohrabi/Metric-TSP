import Reservations.PathEndCharges

/-! # Keeping the same charged ends through the two-color schedule

Successor reservations change only the charged tree labels. Thus
taking the stronger of the two replies may retain the same bypass.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun.Decision
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Route
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
  {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
  {U V W Y : Piece n} {e b : Label q.final.card}
  {D : P.Decision A G J}

theorem release_all_same (D : P.Decision A G J) (hj : J ∈ q.blocks.blocks)
    (F : Finset (Piece n)) (w : Piece n → ℝ)
    (sep : ∀ U ∈ F, ∀ V ∈ F, ¬(q.indexed P.tree).Adj U V)
    (h : ∀ U ∈ F, ∃ V e, D.May U V e ∧ w U ≤ P.releaseValue U V e) :
    ∃ D' : P.Decision A G J, D'.ends = D.ends ∧ P.credit J D.kit + (∑ U ∈ F, w U) ≤ P.credit J D'.kit := by
  induction F using Finset.induction_on generalizing D with
  | empty => exact ⟨D,rfl,by simp⟩
  | @insert U F hU ih =>
    obtain ⟨V,e,he,hw⟩ := h U (mem_insert_self _ _)
    have hf : F ⊆ insert U F := subset_insert _ _
    have remain (W) (hW : W ∈ F) :
        ∃ Y b, (May.reserve hj he).May W Y b ∧ w W ≤ P.releaseValue W Y b := by
      obtain ⟨Y,b,hb,hv⟩ := h W (hf hW)
      exact ⟨Y,b,he.persists hj hb (fun eq => hU (eq.symm ▸ hW))
        (sep _ (mem_insert_self _ _) _ (hf hW)),hv⟩
    obtain ⟨D',eq,hd⟩ := ih (May.reserve hj he)
      (fun i hi j hj => sep _ (hf hi) _ (hf hj)) remain
    rw [he.credit hj] at hd
    rw [sum_insert hU]
    exact ⟨D',eq,by linarith only [hd,hw]⟩

theorem release_half_same (D : P.Decision A G J) (hj : J ∈ q.blocks.blocks)
    (F : Finset (Piece n)) (w : Piece n → ℝ)
    (h : ∀ U ∈ F, ∃ V e, D.May U V e ∧ w U ≤ P.releaseValue U V e) :
    ∃ D' : P.Decision A G J, D'.ends = D.ends ∧ P.credit J D.kit + (∑ U ∈ F, w U)/2 ≤ P.credit J D'.kit := by
  obtain ⟨V,hV,ha,hb⟩ := P.half_color F w
  obtain ⟨D',eq,hd⟩ := D.release_all_same hj V w ha (fun U hu => h U (hV hu))
  exact ⟨D',eq,(add_le_add le_rfl hb).trans hd⟩

theorem improve_same (D : P.Decision A G J) (hj : J ∈ q.blocks.blocks) :
    ∃ D' : P.Decision A G J, D'.ends = D.ends ∧ D.boosted ≤ P.credit J D'.kit := by
  obtain ⟨D',eq,hd⟩ := D.release_half_same hj (J.filter fun U => 0 < D.value U) D.value
    (fun U hu => D.attain (mem_filter.mp hu).2)
  have hh : (∑ U ∈ J.filter (fun U => 0 < D.value U), D.value U) =
      ∑ U ∈ J, D.value U := by
    refine sum_subset (filter_subset _ _) fun U hu hn => ?_
    exact le_antisymm (le_of_not_gt (fun hp => hn (mem_filter.mpr ⟨hu,hp⟩))) (D.value_nn _)
  rw [hh] at hd
  exact ⟨D',eq,hd⟩

end Reservations.Bands.Region.Schedule.PriceRun.Decision

namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Route
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J F : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  {D : P.Decision A G J}

theorem protected_same (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hd : P.Preserves A G J D F) :
    ∃ D' : P.Decision A G J, D'.ends = D.ends ∧ P.credit J D.kit +
      R.price*(∑ U ∈ J, q.clearPart (q.portion P.tree J) J G F U)/2 ≤ P.credit J D'.kit := by
  have h₁ (U) (hu : U ∈ J) :
      R.price*q.clearPart (q.portion P.tree J) J G F U ≤ D.value U := by
    rw [clearPart]
    split
    next h =>
      rw [eligibleAt]
      split
      next he =>
        rcases (q.prize_nn (q.portion P.tree J) J U).eq_or_lt with hh|hh
        · rw [← hh,mul_zero]
          exact D.value_nn _
        obtain ⟨V,hv,hp⟩ := q.positive_prize hx (mem_filter.mp hj).1 hh
        obtain ⟨_,ho,W,a,_⟩ := q.options_mem.mp hv
        obtain ⟨e,hm⟩ := hd U hu h.1 ho he V W a
        have ht : q.neighbors U = {V,W} := by
          have hs := q.usable_neighbors (q.blocks.sub _ (mem_filter.mp hj).1) U
          rw [a.full] at hs
          refine (eq_of_subset_of_card_le hs ?_).symm
          rw [card_pair a.different]
          exact h.2
        rw [hp] at hh ⊢
        exact (P.full_value (mem_filter.mp hj).1 ho a hm.tree ht hh).trans hm.credit_le
      rw [mul_zero]
      exact D.value_nn _
    rw [mul_zero]
    exact D.value_nn _
  obtain ⟨D',eq,hd'⟩ := D.improve_same (mem_filter.mp hj).1
  have h := sum_le_sum h₁
  rw [← mul_sum] at h
  unfold Decision.boosted at hd'
  exact ⟨D',eq,by linarith only [hd',h]⟩

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.protected_same
