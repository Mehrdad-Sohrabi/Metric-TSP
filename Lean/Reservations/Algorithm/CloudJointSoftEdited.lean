import CloudJointSoftBase
import CloudJointSoftHalf

/-! # A single optimized score covers every baseline at a fixed edit

The two endpoints of the bypass and the two tree neighbors form a mask
of size at most four. The same soft optimization pays for both the
unmasked two-color bound and the trimmed sparse objective. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 2600000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U p t : Piece n}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem soft_jump (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    (y : q.EditJump (q.portion P.tree J) J U)
    {cap : ℝ} (cap_ge : ∀ s : SoftEdit y G p t,
      R.price*(1-(Column.theta:ℝ)-Column.rho) + P.softScore s.r {U} ≤ cap) :
    R.price*P.improved A G J ≤ cap ∧
    R.price*(1-(Column.theta:ℝ)-Column.rho + (∑ V ∈ J, y.gain G p t V)/3) ≤ cap ∧
    R.price*(1-(Column.theta:ℝ)-Column.rho + Packing.best R J (y.gain G p t)) ≤ cap := by
  let tree := P.atTree (mem_filter.mp hj).1
  have hs : 0 < R.price := d.positive _
  have yes : (J ∩ A.edits G).Nonempty := ⟨U,hu⟩
  obtain ⟨_,_,odd,_⟩ := A.edited_test G (mem_filter.mp hj).1 hu
  have bound (b : q.HardChoice (q.portion P.tree J) J) (r : b.Release)
      (pos : ∀ V ∈ b.selected, 0 < y.gain G p t V) :
      P.softScore r {U} ≤ cap - R.price*(1-(Column.theta:ℝ)-Column.rho) :=
    le_sub_iff_add_le'.mpr (cap_ge ⟨b,r,pos⟩)
  have value (V) (_ : V ∈ J) (h : 0 < y.gain G p t V) :
      y.gain G p t V = P.survivor (J:=J) {U} V := by
    have eq : q.bond q.F V U = q.bond q.F U V := by
      unfold bond
      rw [pairSum_comm x V U]
      by_cases edge : (q.indexed q.F).Adj V U
      · rw [ite_eq_left edge,ite_eq_left edge.symm]
      rw [ite_eq_right edge,ite_eq_right (fun e => edge e.symm)]
    rw [survivor,sum_singleton,eq]
    exact (y.gain_info hx h).2.2.2
  obtain ⟨packed,third⟩ := P.sparse_score hx hj (y.gain G p t)
    (fun _ _ h => (y.gain_info hx h).2.2.1) value
    (fun b r pos _ hv => (show SoftEdit y G p t from ⟨b,r,pos⟩).after_ne hx tree a odd hv)
    bound
  have half := P.clear_half hx hj G (y.mask p t) (y.gain G p t) (P.clear_gain hx hj a y G)
  have remain := (A.blocks J hj).remaining_positive G hx hq hj (ha J hj) (y.mask_small p t)
  have half' := (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right remain (by norm_num : (0:ℝ) ≤ 2)).trans half) hs.le).trans packed
  have nn : 0 ≤ R.price * ((∑ V ∈ J, y.gain G p t V)/3) :=
    mul_nonneg hs.le (div_nonneg (sum_nonneg (fun _ _ => y.gain_nn ..)) (by norm_num))
  refine ⟨?_,?_,?_⟩
  · rw [improved,ite_eq_left hj,mul_max_of_nonneg _ _ hs.le,allowance,ite_eq_left yes,
      withHalves,ite_eq_left yes,RegionalDirections.blockBill,dite_eq_left hj]
    exact max_le (by linarith only [nn,third]) (by linarith only [half'])
  · rw [mul_add]; exact le_sub_iff_add_le'.mp third
  rw [mul_add]; exact le_sub_iff_add_le'.mp packed

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.soft_jump
