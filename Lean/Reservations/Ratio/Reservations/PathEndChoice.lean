import Reservations.PathEndHalf

/-! # Simultaneous response with the actual endpoint allowance -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem end_choice (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    (y : q.EditJump (q.portion P.tree J) J U) :
    ∃ D : P.Decision A G J, R.price * P.improved A G J ≤ P.credit J D.kit ∧
      R.price*(1-(Column.theta:ℝ)-Column.rho + (∑ V ∈ J, y.gain G p t V)/3) ≤
        P.credit J D.kit ∧ D.ends ≤ y.oddEnds G := by
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  obtain ⟨_,ho,odd,_⟩ := A.edited_test G hb hu
  obtain ⟨b,hb',eb⟩ := OnTree.realizes (a.matched tree.connect)
  obtain ⟨e,he,ea⟩ := OnTree.realizes (a.flip.matched tree.connect)
  have yes : (J ∩ A.edits G).Nonempty := ⟨_,hu⟩
  have hs : 0 ≤ R.price := (d.positive R.level).le
  obtain ⟨m⟩ := y.choose_mixed hx hj tree G p t
  let M := P.mixedChoice A G hb hu m (m.valid hx hj tree a ho odd he ea)
  have hM : M.ends ≤ y.oddEnds G := by
    refine M.edited hb y fun i hi hn => ?_
    exact ite_eq_left ((mem_insert.mp hi).resolve_right (fun hh => hn (mem_inter.mp hh).2))
  have hprice : R.price*(1-(Column.theta:ℝ)-Column.rho + (∑ V ∈ J, y.gain G p t V)/3)
      ≤ P.credit J M.kit :=
    le_sub_iff_add_le'.mpr (m.credit hx tree a ho odd he hb' ea eb)
  have base : R.price*P.allowance A G J ≤ P.credit J M.kit := by
    rw [allowance,ite_eq_left yes]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (div_nonneg (sum_nonneg (fun V _ => y.gain_nn G p t V)) (by norm_num))) hs) hprice
  have hv := y.jump.toBypass.valid tree a ho odd he ea
  let D := P.bypassChoice A G hb hu y.jump hv
  have hD : D.ends ≤ y.oddEnds G := by
    refine D.edited hb y fun i hi hn => ?_
    exact ite_eq_left ((mem_insert.mp hi).resolve_right (fun hh => hn (mem_inter.mp hh).2))
  have hc : R.price*(1-(Column.theta:ℝ)-Column.rho) ≤ P.credit J D.kit :=
    le_sub_iff_add_le'.mpr (y.jump.credit tree ho a.different he hb' ea eb)
  obtain ⟨mask,hf,hd⟩ := P.bypass_preserves A G hj hu a y.jump hv
  obtain ⟨D',eq,hD'⟩ := P.protected_same A G hx hj hd
  have h₁ := (A.blocks J hj).remaining_positive G hx hq hj (ha J hj) hf
  have h₂ := mul_le_mul_of_nonneg_left h₁ hs
  have half : R.price*P.withHalves A G J ≤ P.credit J D'.kit := by
    rw [withHalves,ite_eq_left yes,RegionalDirections.blockBill,dite_eq_left hj]
    change P.credit J D.kit + _ ≤ _ at hD'
    linarith only [hc,hD',h₂]
  rw [improved,ite_eq_left hj,mul_max_of_nonneg _ _ hs]
  rcases le_total (P.credit J M.kit) (P.credit J D'.kit) with h|h
  · exact ⟨D',max_le (base.trans h) half,hprice.trans h,eq.trans_le hD⟩
  exact ⟨M,max_le base (half.trans h),hprice,hM⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.end_choice
