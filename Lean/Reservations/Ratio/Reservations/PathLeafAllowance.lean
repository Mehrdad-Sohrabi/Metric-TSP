import Reservations.PathPrivateTerminal

/-!
# Lemma 6.2, allowance at a leaf attachment

The individual child budget can pay the shortfall min(1,e_w/2)
at a leaf. This uses precisely the displayed bounds on B_w and t_w.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Exposure
set_option maxHeartbeats 2100000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U : Piece n}

theorem small_half (hx : x ∈ subtourLP n) (hu : U ∈ q.final)
    (he : cutSum x U - 2 ≤ (Column.y:ℝ)) (hb : R.outer U ≤ 1/2) :
    (cutSum x U-2)/2 ≤ allowance R U := by
  have ht : (Column.theta:ℝ) < 1 := Incidence.paperPolicy.theta_lt
  simp only [allowance,ite_eq_left he,ite_eq_left hb]
  split
  · exact div_le_div_of_nonneg_left (R.child_excess hx (q.final_sub hu))
      theta_twice (by linarith only [ht])
  exact le_rfl

theorem reserve_high (h : 0 < reserveFee R U) :
    reserveFee R U = R.outer U - 1 - (cutSum x U-2)/2 := by
  unfold reserveFee at h ⊢
  split at h
  next he =>
    rw [ite_eq_left he]
    exact max_eq_left ((lt_max_iff.mp h).resolve_right (lt_irrefl _)).le
  exact (lt_irrefl _ h).elim

theorem leaf_from_outer (hx : x ∈ subtourLP n) (hu : U ∈ q.final) :
    leafAllowance x U ≤ R.outer U - netArt R U := by
  obtain ⟨hi,hb⟩ := le_min_iff.mp (articulation_fee_le R hx U)
  have b := R.outer_nn hx U
  have he := q.allowance_nn hx hu
  rw [netArt,leafAllowance]
  by_cases hs : cutSum x U - 2 ≤ (Column.y:ℝ)
  · refine (min_le_right _ _).trans ?_
    rcases le_or_gt (reserveFee R U) 0 with hr|hr
    · rcases le_or_gt (R.outer U) (1/2) with h|h
      · linarith only [hr,hb,b,q.small_half hx hu hs h]
      have hy : (Column.y:ℝ) ≤ 1/2 := by norm_num [Column.y]
      linarith only [hr,h,hi,he,hy,hs]
    linarith only [reserve_high hr,hi,he]
  refine (min_le_left _ _).trans ?_
  rw [reserveFee,ite_eq_right hs]
  simp only [allowance,ite_eq_right hs]
  split
  · linarith only [hb,min_le_right (1:ℝ) (R.outer U)]
  next ha =>
    rw [articulationFee,ite_eq_right ha]
    linarith only [le_max_left (1-R.outer U) 0]

theorem joint_not_ordinary (hj : U ∈ q.joints) : U ∉ q.ordinary := by
  intro ho
  obtain ⟨_,_,J,hb,_,hu,_⟩ := mem_filter.mp ho
  exact q.ordinary_avoids hb hu ho hj

theorem netArt_of_quiet (hx : x ∈ subtourLP n) (hu : U ∈ q.final)
    (h : q.loss U ≤ cutSum x U - 2) : netArt R U ≤ 0 := by
  obtain ⟨hi,hb⟩ := le_min_iff.mp (articulation_fee_le R hx U)
  have b := q.exterior_le_loss hx hu
  rw [netArt]
  by_cases hs : cutSum x U - 2 ≤ (Column.y:ℝ)
  · have hy : (Column.y:ℝ) ≤ 1/2 := by norm_num [Column.y]
    have ht := q.small_half hx hu hs (by linarith only [h,b,hy,hs])
    rw [q.reserve_free hx hu (by linarith only [h,b,hy,hs])]
    linarith only [h,hb,b,ht]
  rw [reserveFee,ite_eq_right hs]
  simp only [allowance,ite_eq_right hs]
  split
  · linarith only [hi,min_le_left (1:ℝ) (R.outer U)]
  next ha =>
    rw [articulationFee,ite_eq_right ha]
    linarith only [le_max_right (1-R.outer U) 0]

end Reservations.Bands.Region.Schedule
