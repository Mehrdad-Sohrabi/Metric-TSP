import Reservations.PathParallelSwap

/-!
# A single incidence per ordinary vertex on the repaired covering tree

A double use is possible only at a chordless witness. There the two
positive deficits sum to at most its missing incidence. If just one
is positive, apply its test or untested charge directly.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.HeavyDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T F : Labels q.final.card}
  {U V W : Piece n} (E : q.HeavyDirections J F T) (G : Edges n) (M : Finset (Piece n))

def oneBill (U : Piece n) := E.testCharge G U + q.loss U + q.extra U - E.bypassShare G M U +
    (Column.f:ℝ)*(E.untested U).card

theorem one_budget (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    q.loss U + (∑ V ∈ E.untested U, surcharge x V) +
      (Column.f:ℝ)*(E.untested U).card ≤ E.oneBill G M U := by
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  have ht : 0 ≤ E.testCharge G U := add_nonneg (E.weight_nn G U)
    (mul_nonneg hf (ite_nonneg le_rfl (ite_nonneg zero_le_one le_rfl)))
  unfold oneBill
  linarith only [ht,E.increment_capacity hj hu,E.bypass_le G M U]

theorem one_test (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) : testMass x U (E.tests U) ≤ E.oneBill G M U := by
  have ht : E.testSlot U ≤ 1 := by unfold testSlot; split <;> norm_num
  have h₁ : 0 ≤ ∑ V ∈ E.untested U, surcharge x V := sum_nonneg fun _ _ => surcharge_nn _
  have h₂ : 0 ≤ (Column.f:ℝ)*(E.untested U).card :=
    mul_nonneg Incidence.paperPolicy.nonneg (Nat.cast_nonneg _)
  unfold oneBill
  linarith only [E.test_debit G M hx hq hj hu,h₁,h₂,E.increment_capacity hj hu,
    mul_le_mul_of_nonneg_right ht (q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2))]

theorem one_face (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ E.held U) : face x U V ≤ E.oneBill G M U := by
  by_cases ht : V ∈ E.chosen U
  · exact (single_le_sum (s := E.tests U) (f := face x U) (fun _ _ => face_nn _ _ _)
      (mem_inter.mpr ⟨hv,ht⟩)).trans (E.one_test G M hx hq hj hu)
  have hv' : V ∈ E.untested U := mem_sdiff.mpr ⟨hv,ht⟩
  have h₁ := single_le_sum (f := surcharge x) (s := E.untested U) (fun _ _ => surcharge_nn _) hv'
  have h₂ : (1:ℝ) ≤ (E.untested U).card := by exact_mod_cast one_le_card.mpr ⟨_,hv'⟩
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  linarith only [E.one_budget G M hj hu,q.raw_deficit hx hq hj hu (E.held_sub _ hv),
    h₁,mul_le_mul_of_nonneg_left h₂ hf]

theorem one_clear (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (h : q.neighbors U = usable R.graph J U)
    (he : E.held U = {V,W}) (hne : V ≠ W) :
    testMass x U (E.held U) ≤ E.oneBill G M U := by
  rw [testMass,he,sum_pair hne]
  by_cases hv : face x U V ≤ 0
  · exact (add_le_of_nonpos_left hv).trans (E.one_face G M hx hq hj hu (by rw [he];simp))
  by_cases hw : face x U W ≤ 0
  · exact (add_le_of_nonpos_right hw).trans (E.one_face G M hx hq hj hu (by rw [he];simp))
  have hp : pairSum x U V ≤ 1 := le_of_not_gt fun h =>
    hv (by rw [face,min_eq_left h.le,sub_self])
  have hp' : pairSum x U W ≤ 1 := le_of_not_gt fun h =>
    hw (by rw [face,min_eq_left h.le,sub_self])
  have hu' := (mem_inter.mp hu).1
  have h₂ : q.neighbors U = {V,W} := by
    rw [h,← he]
    refine (eq_of_subset_of_card_le (E.held_sub _) ?_).symm
    rw [he,card_pair hne,q.ordinary_degree (mem_filter.mp hj).1 hu' (mem_inter.mp hu).2]
  have heq : q.loss U = cutSum x U - ∑ Z ∈ q.neighbors U, pairSum x U Z := rfl
  rw [h₂,sum_pair hne] at heq
  rw [face,face,min_eq_right hp,min_eq_right hp']
  have h₁ : 0 ≤ ∑ Y ∈ E.untested U, surcharge x Y := sum_nonneg fun _ _ => surcharge_nn _
  have h₃ : 0 ≤ (Column.f:ℝ)*(E.untested U).card :=
    mul_nonneg Incidence.paperPolicy.nonneg (Nat.cast_nonneg _)
  linarith only [E.one_budget G M hj hu,heq,h₁,h₃,
    R.child_excess hx (q.final_sub (q.ordinary_final (mem_inter.mp hu).2))]

theorem one_debit {D : q.HeavyDirections J H T} (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 2) (hm : 3 ≤ (q.strings J).card)
    (hs : D.Swap E) (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (E.held U) ≤ E.oneBill G M U := by
  rcases (E.untested U).eq_empty_or_nonempty with h|h
  · rw [← E.held_partition,h,union_empty]
    exact E.one_test G M hx hq hj hu
  have hc := card_le_card (E.held_sub U)
  have h₂ := q.ordinary_degree (mem_filter.mp hj).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2
  have hn : 0 < (E.held U).card := card_pos.mpr (h.mono sdiff_subset)
  rcases (by omega : (E.held U).card = 1 ∨ (E.held U).card = 2) with one|two
  · obtain ⟨V,he⟩ := card_eq_one.mp one
    rw [testMass,he,sum_singleton]
    exact E.one_face G M hx hq hj hu (by rw [he];simp)
  obtain ⟨V,W,hne,he⟩ := card_eq_two.mp two
  refine E.one_clear G M hx hq hj hu ?_ he hne
  rcases (E.tests U).eq_empty_or_nonempty with ht'|ht'
  · have eq := E.held_partition U
    rw [ht',empty_union,he] at eq
    have ha : E.untested U ⊆ q.terminals J := hs.ends U
    rw [eq] at ha
    exact q.parallel_sole hj ht hm hu (ha (by simp : V ∈ ({V,W} : Finset _)))
      (ha (by simp : W ∈ ({V,W} : Finset _))) ((eq_of_subset_of_card_le
        (E.held_sub U) (by omega)).symm.trans he)
  exact hs.clear U ht' h

end Reservations.Bands.Region.Schedule.HeavyDirections
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.one_debit
