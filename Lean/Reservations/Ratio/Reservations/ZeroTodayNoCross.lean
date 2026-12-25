import Reservations.ZeroTodayNoBC

/-!
# §13. The crossed lower representation cannot be an upper companion mark

If h_c=t+h_w, delete the slots v, u and c′ down to w. The owner
and top marks become t and h_w. They complete a Fano plane with
the lower double and h_c.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2900000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c f : J} {p a b d e : Bool}

theorem projected_mark {k : ℕ} {d : J → Bool} {v : A}
    (lt : k < D.ht j) (eq : D.iso_project d k (D.mark j) = v) :
    D.IsoPresentAt d k v :=
  ⟨D.slot j (!(d j)),(D.iso_project_mark d lt).trans eq⟩

theorem lower_seven [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) {d : J → Bool} (W X : Arm D j M p) (wx : W.t ≠ X.t)
    (pw : D.IsoPresentAt d (D.ht W.u) (D.mark W.u))
    (pt : D.IsoPresentAt d (D.ht W.u) (remRow D j M p))
    (ps : D.IsoPresentAt d (D.ht W.u) (remRow D j M p + D.mark W.u)) : False := by
  let b := D.value W.t W.b
  let g := D.value X.t X.b
  let w := D.value W.u W.a
  have hb : D.IsoLowSlot (D.ht W.u) b := ⟨_,_,W.lt,rfl⟩
  have hg' : D.IsoLowSlot (D.ht W.u) g :=
    ⟨_,_,X.lt.trans_eq (congrArg D.ht (X.same_top W)),rfl⟩
  have eq : D.mark W.u = b+g := double_mark hh W X wx
  have row : remRow D j M p = w+b := W.eq
  have non {x : A} (nz : x ≠ 0) : x ∉ Submodule.span F ((∅ : Finset A) : Set A) := by
    simpa using nz
  apply D.iso_no_seven (d:=d) hg (D.top W.u W.a).2 hb.off hg'.off ∅ (by simp)
    (non hb.nz) (non hg'.nz) (non (by rw [←eq];exact hh.nz _))
  · exact D.iso_actual_mod (hb.present d)
  · exact D.iso_actual_mod (hg'.present d)
  · exact D.iso_actual_mod (D.iso_slot_present d le_rfl _)
  · rw [←eq]; exact D.iso_actual_mod pw
  · rw [add_comm,←row];exact D.iso_actual_mod pt
  · have e : remRow D j M p + D.mark W.u = w + g := by
      have e := congrArg₂ (· + ·) row eq
      rw [add_assoc w b,←add_assoc b b,double_zero,zero_add] at e
      exact e
    rw [e] at ps
    rw [add_comm]
    exact D.iso_actual_mod ps
  rw [←eq,add_comm,D.mark_partner]
  exact D.iso_actual_mod (D.iso_slot_present d le_rfl _)

theorem forbid_cross [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ)
    (top : D.Top (D.ht M) (D.mark j))
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (B : Arm D j M p) (W X : Arm D j M (!p)) (wx : W.t ≠ X.t) :
    D.mark B.t ≠ remRow D j M (!p) + D.mark W.u := by
  intro h
  let d := fun z => if z = M then !p else if z = B.u then B.a else !B.b
  let n := D.ht W.u
  let π := D.iso_project d n
  have mt := arm_lt top W
  have ut := arm_lt top B
  have wu := ordered_lower reg hh low B W
  have ct : D.Top n (D.mark B.t) := by
    rw [h];exact top_add_below (arm_top W) (D.mark_lower _)
  have wc : n < D.ht B.t := D.lower_top ct (D.mark_lower _)
  have present : D.IsoPresentAt d n (D.mark B.t) := D.iso_mark_present d wc ct.1
  have a : π (D.value M (!p)) = 0 := by
    simpa [d,π,n] using D.iso_project_kill d mt
  have b : π (D.value B.u B.a) = 0 := by
    simpa [d,π,n,ht_ne ut] using D.iso_project_kill d wu
  have c : π (D.value B.t (!B.b)) = 0 := by
    simpa [d,π,ht_ne B.lt,ht_ne (B.lt.trans ut)] using D.iso_project_kill d wc
  have w : π (D.mark B.t) = D.mark B.t := D.iso_project_fix d ct.1
  have f : π (D.value B.t B.b) = D.mark B.t := by
    rw [←D.partner B.t B.b,map_add,c,add_zero] at w
    exact w.trans (D.partner B.t B.b)
  have t : π (remRow D j M (!p)) = remRow D j M (!p) := D.iso_project_fix d (arm_top W).1
  apply lower_seven hg hh W X wx (d:=d)
  · apply projected_mark mt
    change π (D.mark M) = _
    rw [←rem_sum D j M p,map_add,t,B.eq,map_add,b,zero_add,f,h,add_comm _ (D.mark W.u),
      add_assoc,double_zero,add_zero]
  · apply projected_mark (mt.trans (D.lower_top top (D.mark_lower j)))
    have t' : π (D.mark j + D.value M (!p)) = remRow D j M (!p) := t
    rw [map_add,a,add_zero] at t'
    exact t'
  rw [←h]
  exact present

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.forbid_cross
