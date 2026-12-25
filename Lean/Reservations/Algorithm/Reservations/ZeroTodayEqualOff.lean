import Reservations.ZeroTodayEqualRate

/-!
# §13. The exceptional price cannot occur at equal heights

If a + s represents one side and the other side has the same height,
the obstruction G + a′ in the singleton plane must be the mark of s.
The other side is then h_a + s′. Its representation excludes a double
on either side.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c i f : J} {p a b d e : Bool}

theorem double_slot {r : A} (ht : D.Top (D.ht u) r) (tw : twice D r) (a : Bool) :
    ∃ i b, D.ht i < D.ht u ∧ r = D.value u a + D.value i b := by
  obtain ⟨v,h⟩ := tw
  obtain ⟨i,b,l,r'⟩ := h a
  obtain rfl := D.inj (D.unique_top (D.repr_top _ _ l r') ht)
  exact ⟨i,b,l,r'⟩

theorem same_height_plane (reg : D.Regular) (hh : D.Distinct)
    (ne : c ≠ u) (side : remRow D j M p = D.value c b + D.value u a)
    (same : D.height (remRow D j M p) = D.height (remRow D j M (!p)))
    (bad : ∃ s t, D.mark M + D.value c (!b) = D.plane u a s t) :
    D.ht c < D.ht u ∧ remRow D j M (!p) = D.value u (!a) + D.mark c := by
  obtain ⟨s,t,w⟩ := bad
  have tail : remRow D j M (!p) = D.mark c + (D.value u a + D.plane u a s t) := by
    rw [←rem_flip,side,←w,←D.partner c b]
    have h : D.value c b + D.value c (!b) +
        (D.value u a + (D.mark M + D.value c (!b))) =
        D.value c b + D.value u a + D.mark M + (D.value c (!b) + D.value c (!b)) := by abel
    rw [h,double_zero,add_zero]
  have clash {m : ℕ} (ht : D.Top m (remRow D j M p)) (lt : D.ht c ≤ m)
      (low : D.Below m (D.value u a + D.plane u a s t)) : False := by
    have second : D.Top m (remRow D j M (!p)) := by
      rw [← D.unique_top (rem_ge reg hh _ _ _) ht,same];exact rem_ge reg hh j M (!p)
    rw [tail] at second
    exact (lt_irrefl _) (D.lower_top second (D.below_add
      (fun l h => D.mark_lower _ l (lt.trans h)) low))
  have cu : D.ht c < D.ht u := by
    rcases lt_or_gt_of_ne (show D.ht c ≠ D.ht u from fun h => ne (D.inj h)) with l|l
    · exact l
    apply (clash (D.repr_top _ _ l side) le_rfl _).elim
    apply D.below_add (value_below_of_lt _ l)
    intro k h
    rw [plane,map_add,map_smul,map_smul,(D.top u a).1 _ (l.trans_le h),
      D.mark_lower _ _ (l.le.trans h),smul_zero,smul_zero,zero_add]
  refine ⟨cu,?_⟩
  have ht := D.repr_top _ _ cu (side.trans (add_comm _ _))
  rcases D.plane_values u a s t with h|h|⟨d,h⟩
  · exact (hh.sep M c (!b) (add_right_cancel ((w.trans h).trans (double_zero _).symm))).elim
  · rw [tail,h,D.mark_partner,add_comm]
  refine (clash ht cu.le ?_).elim
  rw [h]
  by_cases eq : d = a
  · rw [eq,double_zero]
    exact fun _ _ => map_zero _
  rw [bool_neP eq,D.partner]
  exact D.mark_lower u

theorem equal_off (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (high : 1/4 < tripleRate D j)
    (same : D.height (remRow D j M p) = D.height (remRow D j M (!p)))
    (ne : c ≠ u) (side : remRow D j M p = D.value c b + D.value u a) :
    ¬ ∃ s t, D.mark M + D.value c (!b) = D.plane u a s t := by
  intro h
  obtain ⟨lo,tail⟩ := same_height_plane reg hh ne side same h
  have ht := D.repr_top _ _ lo (side.trans (add_comm _ _))
  have ht' : D.Top (D.ht u) (remRow D j M (!p)) := by
    rw [←D.unique_top (rem_ge reg hh _ _ _) ht,same]; exact rem_ge reg hh j M (!p)
  have ban {i d} (h : remRow D j M (!p) = D.value u (!a) + D.value i d) : False :=
    hh.sep c i d (add_left_cancel (tail.symm.trans h))
  rcases (high_arms reg hh top no high p).2 with first|second
  swap
  · obtain ⟨_,_,_,h⟩ := double_slot ht' second (!a)
    exact ban h
  obtain ⟨f,e,_,other⟩ := double_slot ht first (!a)
  have hu := star_mark (side.trans (add_comm _ _)) other
  obtain ⟨v,i,d,t,li,z⟩ := (high_arms reg hh top no high (!p)).1
  have vu := D.inj (D.unique_top (D.repr_top _ _ li z) ht')
  subst v
  by_cases eq : d = a
  swap
  · rw [bool_neP eq] at z
    exact ban z
  rw [eq] at z
  have w : D.value i t = D.value c (!b) + D.value f e := by
    have e' := z.symm.trans tail
    rw [←D.mark_partner u a,add_assoc,hu,add_right_comm (D.value c b),D.mark_partner] at e'
    exact add_left_cancel e'
  exact slot_add_slot_ne hh _ _ _ _ _ _ w.symm

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.equal_off
