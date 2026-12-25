import Reservations.ZeroTodayUpperGraph

/-!
# §13. The incompatible higher pair with t = h_c + h_f

Select a representation of t containing neither of the direct labels
c,f. One of its two slots avoids both partners as well. Pin the other
one together with c′,f′. The quotient is a seven-point obstruction.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c f : J} {p a b d e : Bool}

theorem not_opposite_pair (hh : D.Distinct) (W : Arm D j M p) :
    remRow D j M p ≠ D.mark W.u + D.mark W.t := by
  intro h
  have z := W.eq.symm.trans h
  rw [←D.partner W.u W.a,←D.partner W.t W.b,add_add_add_comm] at z
  have w := add_left_cancel ((add_zero _).trans z)
  have e := add_right_cancel (w.symm.trans (double_zero _).symm)
  exact ht_ne W.lt (D.slot_unique hh e).1.symm

theorem direct_free (hh : D.Distinct) (B C : Arm D j M p) (W X : Arm D j M (!p))
    (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) (lt : D.ht W.u < D.ht B.u)
    (tail : remRow D j M (!p) = D.mark B.t + D.mark C.t) :
    ∃ L : Arm D j M (!p),
      D.value B.t B.b ≠ D.value L.u L.a ∧ D.value C.t C.b ≠ D.value L.u L.a ∧
      D.value B.t B.b ≠ D.value L.t L.b ∧ D.value C.t C.b ≠ D.value L.t L.b := by
  let c := D.value B.t B.b
  let f := D.value C.t C.b
  have collision : c + f ≠ D.mark W.u := by
    unfold c f
    rw [←double_mark hh B C bc]
    exact hh.inj.ne (ht_ne lt).symm
  have both : D.value W.u W.a + D.value X.u X.a = D.mark W.u := by
    rw [X.same_top W,other_label hh W X wx,D.partner]
  have pair : D.value W.t W.b + D.value X.t X.b = D.mark W.u :=
    (double_mark hh W X wx).symm
  have ban (L : Arm D j M (!p)) : D.mark W.u + D.mark L.t ≠ D.mark B.t + D.mark C.t := by
    rw [W.same_top L,←tail]
    exact (not_opposite_pair hh L).symm
  have ne₁ : D.value W.u W.a ≠ D.value X.u X.a := by
    rw [X.same_top W,other_label hh W X wx]
    exact Isolated.separate hh _ _
  have ne₂ : D.value W.u W.a ≠ D.value X.t X.b := by
    intro h
    exact ht_ne X.lt ((D.slot_unique hh h).1.symm.trans (W.same_top X))
  have ne₃ : D.value W.t W.b ≠ D.value X.u X.a := by
    intro h
    exact ht_ne W.lt ((D.slot_unique hh h).1.trans (X.same_top W))
  have ne₄ : D.value W.t W.b ≠ D.value X.t X.b := fun h => wx (D.slot_unique hh h).1
  have mid {Y L : Arm D j M (!p)}
      (h : c = D.value Y.u Y.a) (t : f = D.value L.t L.b) : False := by
    have u : B.t = W.u := (D.slot_unique hh h).1.trans (Y.same_top W)
    have l : C.t = L.t := (D.slot_unique hh t).1
    exact ban L (by rw [u,l])
  have mid' {Y L : Arm D j M (!p)}
      (h : f = D.value Y.u Y.a) (t : c = D.value L.t L.b) : False := by
    have u : C.t = W.u := (D.slot_unique hh h).1.trans (Y.same_top W)
    have l : B.t = L.t := (D.slot_unique hh t).1
    exact ban L (by rw [u,l,add_comm])
  by_contra! off
  have failed (L : Arm D j M (!p)) :
      c = D.value L.u L.a ∨ f = D.value L.u L.a ∨ c = D.value L.t L.b ∨ f = D.value L.t L.b := by
    by_contra! no
    exact no.2.2.2 (off L no.1 no.2.1 no.2.2.1)
  rcases failed W with l|l|l|l <;> rcases failed X with r|r|r|r
  · exact ne₁ (l.symm.trans r)
  · exact collision (by rw [l,r,both])
  · exact ne₂ (l.symm.trans r)
  · exact mid l r
  · exact collision (by rw [l,r,add_comm,both])
  · exact ne₁ (l.symm.trans r)
  · exact mid' l r
  · exact ne₂ (l.symm.trans r)
  · exact ne₃ (l.symm.trans r)
  · exact mid' r l
  · exact ne₄ (l.symm.trans r)
  · exact collision (by rw [l,r,pair])
  · exact mid r l
  · exact ne₃ (l.symm.trans r)
  · exact collision (by rw [l,r,add_comm,pair])
  exact ne₄ (l.symm.trans r)

theorem orient_pin {n : ℕ} {c f a b y z : A}
    (hy : D.IsoLowSlot n y) (hz : D.IsoLowSlot n z)
    (cy : c ≠ y) (fy : f ≠ y) (cz : c ≠ z) (fz : f ≠ z)
    (cf : c ≠ f) (yz : y ≠ z) (eq : y+z = c+f+(a+b)) :
    ∃ s v : A, D.IsoLowSlot n s ∧ D.IsoLowSlot n v ∧
      c ≠ v ∧ f ≠ v ∧ s ≠ a ∧ s ≠ b ∧ s ≠ v ∧ c ≠ s ∧ f ≠ s ∧
      y+z = s+v ∧ c+f+s = a+b+v := by
  have other (s v : A) (e : y+z = s+v) : c+f+s = a+b+v := by
    rw [show c+f = s+v+(a+b) by rw [←e,eq,add_assoc,double_zero,add_zero],
      add_right_comm,add_right_comm s v s,double_zero,zero_add,add_comm]
  have off : y ≠ a ∧ y ≠ b ∨ z ≠ a ∧ z ≠ b := by
    have no : y+z ≠ a+b := by
      intro bad
      have w := add_right_cancel (eq.symm.trans (bad.trans (zero_add _).symm))
      exact cf (add_right_cancel (w.trans (double_zero _).symm))
    by_cases h : y = a
    · exact .inr ⟨fun e => yz (h.trans e.symm),fun e => no (by rw [h,e])⟩
    by_cases g : y = b
    · exact .inr ⟨fun e => no (by rw [g,e,add_comm]),fun e => yz (g.trans e.symm)⟩
    exact .inl ⟨h,g⟩
  rcases off with h|h
  · exact ⟨y,z,hy,hz,cz,fz,h.1,h.2,yz,cy,fy,rfl,other _ _ rfl⟩
  exact ⟨z,y,hz,hy,cy,fy,h.1,h.2,yz.symm,cz,fz,add_comm _ _,other _ _ (add_comm _ _)⟩

theorem forbid_bc [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ)
    (top : D.Top (D.ht M) (D.mark j))
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (B C : Arm D j M p) (W X : Arm D j M (!p)) (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) :
    remRow D j M (!p) ≠ D.mark B.t + D.mark C.t := by
  intro tail
  obtain ⟨L,cy,fy,cz,fz⟩ := direct_free hh B C W X bc wx (ordered_lower reg hh low B W) tail
  let n := D.ht B.u
  let c := D.value B.t B.b
  let f := D.value C.t C.b
  let d := D.value B.t (!B.b)
  let e := D.value C.t (!C.b)
  let a := D.value B.u B.a
  let del : J → Bool := fun _ => p
  have cl : D.ht C.t < n := C.lt.trans_eq (congrArg D.ht (C.same_top B))
  have wl : D.ht L.u < n := ordered_lower reg hh low B L
  have hc : D.IsoLowSlot n c := ⟨_,_,B.lt,rfl⟩
  have hf : D.IsoLowSlot n f := ⟨_,_,cl,rfl⟩
  have hd : D.IsoLowSlot n d := ⟨_,_,B.lt,rfl⟩
  have he : D.IsoLowSlot n e := ⟨_,_,cl,rfl⟩
  have hy : D.IsoLowSlot n (D.value L.u L.a) := ⟨_,_,wl,rfl⟩
  have hz : D.IsoLowSlot n (D.value L.t L.b) := ⟨_,_,L.lt.trans wl,rfl⟩
  have cf : c ≠ f := fun h => bc (D.slot_unique hh h).1
  have yz : D.value L.u L.a ≠ D.value L.t L.b := fun h => ht_ne L.lt (D.slot_unique hh h).1.symm
  have eq : D.value L.u L.a + D.value L.t L.b = c+f+(d+e) := by
    rw [←L.eq,tail]
    unfold c f d e
    rw [add_add_add_comm (D.value B.t _),D.partner,D.partner]
  obtain ⟨s,v,hs,hv,cv,fv,sd,se,sv,cs,fs,hvs,dep⟩ :=
    orient_pin hy hz cy fy cz fz cf yz eq
  have pr : D.IsoPresentAt del n a := D.iso_slot_present del le_rfl _
  have pa : D.IsoPresentAt del n (c+a) := by
    rw [add_comm c a,←B.eq]
    exact rem_present top B
  have pb : D.IsoPresentAt del n (c+a+(s+v)) := by
    rw [add_comm c a,←B.eq,←hvs,←L.eq,rem_sum]
    exact upper_present top B (lower_below reg hh low B)
  have pab : D.IsoPresentAt del n (c+f+a) := by
    have hu : D.mark B.u = c+f := double_mark hh B C bc
    rw [←hu,add_comm]
    unfold a
    rw [D.mark_partner]
    exact D.iso_slot_present del le_rfl _
  exact pin_three hg hh hc hf hs hd he hv (Isolated.separate hh _ _)
    (fun h => bc (D.slot_unique hh h).1) cv (fun h => bc (D.slot_unique hh h).1.symm)
    (Isolated.separate hh _ _) fv sd se sv cf cs fs dep (D.top B.u B.a).2 pr pa pb pab

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.forbid_bc
