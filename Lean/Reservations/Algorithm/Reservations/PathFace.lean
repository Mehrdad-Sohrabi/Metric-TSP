import Reservations.PathOptions

/-! # Accounting for both directions using only one incidence -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

theorem face_nn (x : Vec n) (U V : Piece n) : 0 ≤ face x U V :=
  sub_nonneg.mpr (min_le_left _ _)

theorem face_value (hl : 0 ≤ q.loss U) (V) :
    face x U V ≤ q.loss U + max 0 (q.testCredit U V) := by
  unfold testCredit face
  rcases le_total 1 (pairSum x U V) with h|h
  · rw [min_eq_left h,sub_self]
    exact add_nonneg hl (le_max_left _ _)
  rw [min_eq_right h]
  linarith only [le_max_right (0:ℝ) (1-q.loss U-pairSum x U V)]

theorem trial_bill (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) :
    q.trialBill H J U ≤ (if U ∈ q.ordinary then q.loss U else 0) + q.prize H J U := by
  rcases (q.options H J U).eq_empty_or_nonempty with eq | ⟨V,hv⟩
  · rw [trialBill,prize,eq,sum_empty,sum_empty,add_zero]
    exact ite_nonneg (sub_nonneg.mpr (q.link_budget hx (q.blocks.sub _ hj hu))) le_rfl
  have ho := (q.options_mem.mp hv).2.1
  have hl : 0 ≤ q.loss U := sub_nonneg.mpr (q.link_budget hx (q.blocks.sub _ hj hu))
  rw [ite_eq_left ho]
  by_cases h : ∃ W ∈ q.options H J U, V ≠ W
  · obtain ⟨W,hw,ne⟩ := h
    obtain ⟨eq,loss⟩ := q.both_options hj hv hw ne
    rw [trialBill,prize,eq,sum_pair ne,sum_pair ne]
    by_cases hv' : 1 ≤ pairSum x U V
    · have ev : face x U V = 0 := by rw [face,min_eq_left hv',sub_self]
      rw [ev]
      linarith only [q.face_value hl W,le_max_left 0 (q.testCredit U V)]
    by_cases hw' : 1 ≤ pairSum x U W
    · have ew : face x U W = 0 := by rw [face,min_eq_left hw',sub_self]
      rw [ew]
      linarith only [q.face_value hl V,le_max_left 0 (q.testCredit U W)]
    rw [face,face,min_eq_right (le_of_not_ge hv'),min_eq_right (le_of_not_ge hw')]
    linarith only [loss,R.child_excess hx (q.final_sub (q.blocks.sub J hj hu)),
      le_max_left 0 (q.testCredit U V),le_max_left 0 (q.testCredit U W)]
  have eq : q.options H J U = {V} := Subset.antisymm
    (fun W hw => mem_singleton.mpr (by_contra fun hn => h ⟨W,hw,Ne.symm hn⟩))
    (singleton_subset_iff.mpr hv)
  rw [trialBill,prize,eq,sum_singleton,sum_singleton]
  exact q.face_value hl V

theorem prize_max (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) (U) :
    q.prize H J U ≤ Incidence.paperPolicy.fH := by
  by_cases h : 0 < q.prize H J U
  · obtain ⟨V,hv,eq⟩ := q.positive_prize hx (mem_filter.mp hj).1 h
    obtain ⟨_,ho,_,a,_⟩ := q.options_mem.mp hv
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    obtain ⟨hh,hl,_⟩ := mem_filter.mp ho
    obtain ⟨_,_,_,_,he,_⟩ := mem_filter.mp hh
    have m := (q.heavy hx hq (q.blocks.sub J hj) hb a.inside
      (q.witness_neighbors hj a.inside ho) he hl (q.options_sub hv)).1
    have ht : Incidence.paperPolicy.f+surcharge x V ≤ Incidence.paperPolicy.fH := by
      rw [surcharge,← add_sub_assoc,add_sub_cancel_left]
      unfold Incidence.Policy.threshold
      split
      · exact Incidence.paperPolicy.ordered.trans Incidence.paperPolicy.ordered'
      split
      · exact Incidence.paperPolicy.ordered'
      exact le_rfl
    rw [eq,testCredit]
    linarith only [m,ht]
  exact (le_of_not_gt h).trans (by norm_num [Incidence.paperPolicy,Column.fH])

end Reservations.Bands.Region.Schedule
