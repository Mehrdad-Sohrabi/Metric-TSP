import Reservations.ZeroNextBoth

/-!
# §13. The last shift forces a single upper representation

If r=u+c=u′+f and t=h_u+c′ then t=h_c+f. Contract c′ and one
summand of t after projecting the owner to r. The other summand
becomes c+f. The four high points are u, u′, r, and the upper mark.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

variable [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ)
include reg hh hg

theorem last_forbidden (h : Higher D j M p) (B C : Arm D j M p) (bc : B.t ≠ C.t)
    (s : lastShift B) (W : Arm D j M (!p)) : False := by
  let a := D.value B.t B.b
  let b := D.value C.t C.b
  let v := D.value B.t (!B.b)
  let w := D.value W.u W.a
  let y := D.value W.t W.b
  let u := D.value B.u B.a
  let δ : J → Bool := fun _ => p
  have fc : D.ht C.t < D.ht B.u := C.lt.trans_eq (congrArg D.ht (C.same_top B))
  have wc := ordered_lower reg hh h.low B W
  have ha : D.IsoLowSlot (D.ht B.u) a := ⟨_,_,B.lt,rfl⟩
  have hb : D.IsoLowSlot (D.ht B.u) b := ⟨_,_,fc,rfl⟩
  have hv : D.IsoLowSlot (D.ht B.u) v := ⟨_,_,B.lt,rfl⟩
  have hw : D.IsoLowSlot (D.ht B.u) w := ⟨_,_,wc,rfl⟩
  have hy : D.IsoLowSlot (D.ht B.u) y := ⟨_,_,W.lt.trans wc,rfl⟩
  have mark : D.mark B.u = a+b := double_mark hh B C bc
  have tail : a+b+v = w+y := by
    rw [←mark];exact Eq.trans (Eq.symm s) W.eq
  have aw : a ≠ w := by
    intro e
    rw [←e,add_assoc] at tail
    exact hy.no_sum hh hb hv (add_left_cancel tail).symm
  have bw : b ≠ w := by
    intro e
    rw [←e,add_comm a b,add_assoc] at tail
    exact hy.no_sum hh ha hv (add_left_cancel tail).symm
  have indep : a+b ≠ v+w := by
    intro e
    rw [e,add_right_comm v w,double_zero,zero_add] at tail
    exact hy.nz (add_left_cancel (tail.symm.trans (add_zero _).symm))
  have slot : a+b+(v+w) = y := by
    rw [←add_assoc,tail,add_right_comm,double_zero,zero_add]
  have r : a+u = remRow D j M p := (add_comm _ _).trans B.eq.symm
  have topMark : b+u+v = D.mark M := by
    have t : remRow D j M (!p) = a+b+v := by rw [←mark];exact s
    have e : b+u+v = b+u+v+(a+a) := by rw [double_zero,add_zero]
    rw [←rem_sum D j M p,←r,t,e]
    ac_rfl
  have alt : a+b+u = D.value B.u (!B.a) := by
    rw [←mark,add_comm];exact D.mark_partner _ _
  refine pin_two hg hh ha hb hv hw (Isolated.separate hh _ _)
    (fun z => bc (D.slot_unique hh z).1.symm) aw bw
    (fun z => bc (D.slot_unique hh z).1) indep
    (D.top B.u B.a).2 (D.iso_slot_present δ le_rfl _)
    (.inr (.inr (.inr ?_))) (.inl ?_) (.inr (.inl ?_)) (.inl ?_)
  · rw [slot];exact hy.present _
  · rw [r];exact rem_present h.top B
  · rw [topMark];exact upper_present h.top B (lower_below reg hh h.low B)
  rw [alt];exact D.iso_slot_present δ le_rfl _

theorem last_shape (h : Higher D j M p) {B : Arm D j M p} (s : lastShift B) :
    ¬twice D (remRow D j M p) ∧ twice D (remRow D j M (!p)) := by
  have lower := high_arms reg hh h.top h.no h.high (!p)
  have one : ¬twice D (remRow D j M p) := by
    intro tw
    obtain ⟨C,bc⟩ := extra_arm hh B tw
    obtain ⟨u,c,a,b,l,t⟩ := lower.1
    exact last_forbidden reg hh hg h B C bc s ⟨u,c,a,b,l,t⟩
  exact ⟨one,((high_arms reg hh h.top h.no h.high p).2.resolve_left one)⟩

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.last_shape
