import Reservations.ZeroTodaySpan

/-!
# §13. No isolated vertex on the higher side of the pairing graph

An obstruction at both lower labels would place the two partner slots
of the same index in two disjoint lower positions. The only indirect
placement forces each of the two lower heights to be less than the other.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M c f : J} {p a b : Bool}

theorem shifted_flip (W : Arm D j M p) {r : A} (e : shiftedPair W r) :
    shiftedPair W (r + D.mark W.u) := by
  obtain ⟨d,h⟩ := e
  exact ⟨!d,by rw [h,add_right_comm,D.mark_partner]⟩

theorem shifted_alternative (hh : D.Distinct) (W X : Arm D j M p) (wx : W.t ≠ X.t)
    (z : A) (a : Bool) (h : shiftedPair W (z + D.value W.u a)) :
    z = D.value W.t (!W.b) ∨ D.mark W.t = z + D.value X.t X.b := by
  obtain ⟨e,eq⟩ := h
  by_cases same : e = a
  · rw [same,add_comm z] at eq
    exact .inl (add_left_cancel eq)
  rw [bool_neP same,add_comm z,←D.mark_partner,add_assoc] at eq
  have t := add_left_cancel eq
  rw [double_mark hh W X wx,add_right_comm,D.partner] at t
  right
  rw [t,add_assoc,double_zero,add_zero]

theorem mark_order {v t : J} {e d : Bool} (hh : D.Distinct) (ne : v ≠ t)
    (h : D.mark v = D.value c e + D.value t d) : D.ht t < D.ht v := by
  have ct : c ≠ t := by
    intro eq
    subst c
    by_cases de : d = e
    · rw [de,double_zero] at h
      exact hh.nz v h
    rw [bool_neP de,D.partner] at h
    exact ne (hh.inj h)
  rcases lt_or_gt_of_ne (show D.ht c ≠ D.ht t from fun x => ct (D.inj x)) with l|l
  · exact D.lower_top (D.repr_top _ _ l (h.trans (add_comm _ _))) (D.mark_lower _)
  exact l.trans (D.lower_top (D.repr_top _ _ l h) (D.mark_lower _))

theorem shifted_both (hh : D.Distinct)
    (W X : Arm D j M p) (wx : W.t ≠ X.t) (cf : c ≠ f)
    (h : shiftedPair W (D.value c a + D.value f b))
    (g : shiftedPair X (D.value c (!a) + D.value f b)) : False := by
  have top := shifted_top h
  rcases sum_top_owner cf rfl top with eq|eq
  · have e := shifted_flip W h
    rw [←eq,add_right_comm,D.mark_partner] at e
    exact shifted_ne hh W X wx e g
  have first := shifted_alternative hh W X wx (D.value c a) b (by rw [←eq];exact h)
  have uf := (X.same_top W).trans eq.symm
  have second := shifted_alternative hh X W wx.symm (D.value c (!a)) b (by rw [uf];exact g)
  rcases first with l|l <;> rcases second with r|r
  · exact wx ((D.slot_unique hh l).1.symm.trans (D.slot_unique hh r).1)
  · obtain ⟨cc,aa⟩ := D.slot_unique hh l
    rw [cc,aa,Bool.not_not,double_zero] at r
    exact hh.nz X.t r
  · obtain ⟨cc,aa⟩ := D.slot_unique hh r
    have e : a = X.b := by simpa using congrArg Bool.not aa
    rw [cc,e,double_zero] at l
    exact hh.nz W.t l
  exact (mark_order hh wx l).asymm (mark_order hh wx.symm r)

theorem separate_top {t : ℕ} {y : A} (ne : c ≠ f)
    (eq : y = D.value c a + D.value f b)
    (lo : D.Top t (D.mark c)) (hi : D.Top t y) : False := by
  have lower := D.lower_top lo (D.mark_lower _)
  rcases lt_or_gt_of_ne (show D.ht c ≠ D.ht f from fun z => ne (D.inj z)) with l|l
  · exact (lower.trans l).ne (D.unique_top hi (D.repr_top _ _ l (eq.trans (add_comm _ _))))
  exact lower.ne (D.unique_top hi (D.repr_top _ _ l eq))

theorem higher_neighbor [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (h : Higher D j M p) (ok : ¬fault D j M p)
    (ns : ¬starShape D j) (B C : Arm D j M p) (W X : Arm D j M (!p))
    (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) : possibleAcross B W ∨ possibleAcross B X := by
  by_contra! bad
  obtain ⟨v,v',a⟩ := shift_failure reg hh hg h ok ns B C W X bc wx bad.1
  obtain ⟨w,w',b⟩ := shift_failure reg hh hg h ok ns B C X W bc wx.symm bad.2
  have ht := shifted_top a
  have ht' := shifted_top b
  rw [X.same_top W] at ht'
  have first := double_mark hh B C bc
  have second := alt_mark hh B C bc
  rcases v' with rfl|rfl|rfl <;> rcases w' with rfl|rfl|rfl
  · exact shifted_ne hh W X wx a b
  · exact separate_top bc first ht' ht
  · rw [first] at a
    rw [second] at b
    exact shifted_both hh W X wx bc a b
  · exact separate_top bc first ht ht'
  · exact shifted_ne hh W X wx a b
  · exact separate_top bc second ht ht'
  · rw [second] at a
    rw [first] at b
    exact shifted_both hh X W wx.symm bc b a
  · exact separate_top bc second ht' ht
  exact shifted_ne hh W X wx a b

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.higher_neighbor
