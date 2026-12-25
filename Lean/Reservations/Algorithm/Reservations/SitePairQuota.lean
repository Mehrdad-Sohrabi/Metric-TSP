import Reservations.SitePairChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Root quota and ordinary head eligibility with a mate direction (§§8,12) -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {Z : SiteRequests L} {a : Fin L.m → ℝ} {C : ChildTrees D}
  (rx : RationalData x)

theorem pairPortion_split (i : Fin L.m) :
    pairPortion L rx i (L.U i) + pairPortion L rx i (L.V i) =
      pairPortion L rx i (smallerEnd L i) := by
  change pairPortion L rx i (L.step i).U + pairPortion L rx i (L.step i).V = _
  unfold pairPortion smallerEnd
  by_cases h : (L.trial i).left ≤ (L.trial i).right <;>
    simp [h,(L.avail i).adj.ne,(L.avail i).adj.ne.symm]

theorem pair_quota (H : Z.Selection) (E : H.plan.Placed C) (ha : FarDirections L a)
    (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    H.outgoing i U + farPortion L a i U + Z.incoming i U/2 +
      (pairPortion L rx i (L.U i) + pairPortion L rx i (L.V i))/2 ≤ 4 := by
  obtain ⟨_,ho,_,_,hi,_⟩ := H.eligible E i hu
  have ha' : farPortion L a i U ≤ 1 := by
    rw [farPortion]
    split
    · rcases le_or_gt (a i) 0 with h|h
      · exact h.trans zero_le_one
      obtain ⟨_,_,_,_,ht,_⟩ := ((ha i).2.1 h).2
      exact ht
    exact zero_le_one
  rw [pairPortion_split]
  linarith only [ho,hi,ha',(pairPortion_bounds L rx i (smallerEnd L i)).2]

theorem pair_range (H : Z.Selection) (E : H.plan.Placed C)
    (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    Z.incoming i U + pairPortion L rx i U = 0 ∨
      HeadSite.ordinaryRange (Grid.excess x U) (Z.incoming i U + pairPortion L rx i U) := by
  obtain ⟨_,_,_,_,hi,_,_,hy⟩ := H.eligible E i hu
  by_cases h : upperPair L rx i ∧ U = smallerEnd L i
  · obtain ⟨_,rfl⟩ := h
    refine Or.inr (.inl ⟨?_,?_⟩)
    · rw [endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)]
      exact high_small_bound L i
    linarith only [hi,(pairPortion_bounds L rx i (smallerEnd L i)).2]
  rw [pairPortion,ite_eq_right h,add_zero]
  by_cases hm : cutSum x U - 2 ≤ (Sites.yPlus:ℝ)
  · refine Or.inr (.inr ⟨?_,hi⟩)
    have h' : (Sites.yPlus:ℝ) = (y:ℝ)+0.0735 := by norm_num [Sites.yPlus,Sites.y,Column.y]
    rw [Grid.excess]
    split
    · norm_num [Column.y]
    exact hm.trans_eq h'
  exact Or.inl (hy (not_le.mp hm))

end Reservations.Assembly
