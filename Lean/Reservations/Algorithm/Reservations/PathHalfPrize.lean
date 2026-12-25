import Reservations.PathBypassWitness
import Reservations.PathExtraOffers
import Reservations.PathProtectedWeight

/-!
# Section 6.3, one half of the clean prizes on the true bypass run

Both the bypass and the subsequent reservations appear in the same
kit. Their prices add, and the unmarked forest remains unchanged.
The ordinary case offers an independent alternative to the thirds
schedule even when every predecessor has a large premium.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Route
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J F : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  {D : P.Decision A G J}

theorem protected_price (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hd : P.Preserves A G J D F) :
    ∃ D' : P.Decision A G J, P.credit J D.kit +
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
  obtain ⟨D',hd'⟩ := D.improve (mem_filter.mp hj).1
  have h := sum_le_sum h₁
  rw [← mul_sum] at h
  unfold Decision.boosted at hd'
  exact ⟨D',by linarith only [hd',h]⟩

def withHalves (J : Finset (Piece n)) :=
  if (J ∩ A.edits G).Nonempty then
    (1-(Column.theta:ℝ)-Column.rho) +
      ((A.blockBill G J).unblocked - (A.blockBill G J).dPlus - 4*(Column.f:ℝ) -
        q.chordWeight (q.portion P.tree J) J G)/2
  else (q.eligibleSum (q.portion P.tree J) J G - q.chordWeight (q.portion P.tree J) J G)/2

theorem attain_halves (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.cyclic) :
    ∃ D : P.Decision A G J, R.price*P.withHalves A G J ≤ P.credit J D.kit := by
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  rw [withHalves]
  split
  next yes =>
    obtain ⟨U,hU⟩ := yes
    obtain ⟨_,ho,hu,p,t,a⟩ := A.edited_test G hb hU
    obtain ⟨z⟩ := q.jump_exists hj tree a
    obtain ⟨b,hb',eb⟩ := OnTree.realizes (a.matched tree.connect)
    obtain ⟨e,he,ea⟩ := OnTree.realizes (a.flip.matched tree.connect)
    have hv := z.toBypass.valid tree a ho hu he ea
    let D := P.bypassChoice A G hb hU z hv
    have hc : R.price*(1-(Column.theta:ℝ)-Column.rho) ≤ P.credit J D.kit :=
      le_sub_iff_add_le'.mpr (z.credit tree ho a.different he hb' ea eb)
    obtain ⟨mask,hf,hd⟩ := P.bypass_preserves A G hj hU a z hv
    obtain ⟨D',hD⟩ := P.protected_price A G hx hj hd
    have h₁ := (A.blocks J hj).remaining_positive G hx hq hj (ha J hj) hf
    rw [RegionalDirections.blockBill,dite_eq_left hj]
    change P.credit J D.kit + _ ≤ _ at hD
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ R.price from (d.positive R.level).le)
    exact ⟨D',by linarith only [hc,hD,h₂]⟩
  next hn =>
    let D := P.uneditedChoice A G hb hn Subset.rfl (tree.plain G) rfl
    obtain ⟨D',hD⟩ := P.protected_price A G hx hj (P.unedited_preserves A G hj hn)
    have hc : P.credit J D.kit = 0 := by
      change P.credit J (copies (q.portion P.tree J) P.labels,0) = _
      simp [credit,Route.charge_eq,cost_copies]
    change P.credit J D.kit + _ ≤ _ at hD
    rw [hc,zero_add,q.clear_and_chord] at hD
    rw [← mul_div_assoc]
    exact ⟨D',hD⟩

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.attain_halves
