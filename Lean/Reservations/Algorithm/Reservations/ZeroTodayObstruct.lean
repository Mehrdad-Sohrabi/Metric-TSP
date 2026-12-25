import Reservations.ZeroTodayNoCross

/-!
# §13. Failure of a crossing is an equality of lower rows

Linear separation in the binary dual gives the complete list of
three candidate rows on each side. The zero choice on either side
is excluded by the lower pivot or by a killed upper ticket.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2900000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M : J} {p : Bool}

def pairForm (a b z : A) := z = a ∨ z = b ∨ z = a+b

theorem binary_pair {x a b : A} (h : x ∈ Submodule.span F ({a,b} : Set A)) :
    x = 0 ∨ pairForm a b x := by
  obtain ⟨u,v,eq⟩ := Submodule.mem_span_pair.mp h
  rcases binary u with rfl|rfl <;> rcases binary v with rfl|rfl <;>
    simp only [zero_smul,one_smul,add_zero,zero_add] at eq
  · exact .inl eq.symm
  · exact .inr (.inr (.inl eq.symm))
  · exact .inr (.inl eq.symm)
  exact .inr (.inr (.inr eq.symm))

theorem blocked {r a b c d : A}
    (nz : r ≠ 0) (ab : ¬pairForm a b r) (cd : ¬pairForm c d r)
    (no : ¬∃ x : Mask A, x r ≠ 0 ∧ x a = 0 ∧ x b = 0 ∧ x c = 0 ∧ x d = 0) :
    ∃ v,pairForm a b v ∧ pairForm c d (v+r) := by
  let U := Submodule.span F ({a,b} : Set A)
  let V := Submodule.span F ({c,d} : Set A)
  have mem : r ∈ U ⊔ V := by
    by_contra h
    obtain ⟨x,one,k⟩ := Submodule.exists_le_ker_of_notMem h
    exact no ⟨x,one,LinearMap.mem_ker.mp (k (Submodule.mem_sup_left (Submodule.subset_span (by simp)))),
      LinearMap.mem_ker.mp (k (Submodule.mem_sup_left (Submodule.subset_span (by simp)))),
      LinearMap.mem_ker.mp (k (Submodule.mem_sup_right (Submodule.subset_span (by simp)))),
      LinearMap.mem_ker.mp (k (Submodule.mem_sup_right (Submodule.subset_span (by simp))))⟩
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp mem
  have left := binary_pair hu
  have right := binary_pair hv
  rcases left with e|e
  · subst u
    rw [zero_add] at eq
    subst v
    exact (right.elim nz cd).elim
  rcases right with w|w
  · subst v
    rw [add_zero] at eq
    subst u
    exact (ab e).elim
  exact ⟨u,e,by rw [←eq,←add_assoc,double_zero,zero_add];exact w⟩

theorem lower_pair_off (W : Arm D j M p) :
    ¬pairForm (D.mark W.u) (D.mark W.t) (remRow D j M p) := by
  have h := arm_top W
  have k (z : A) (l : D.Below (D.ht W.u) z) (e : remRow D j M p = z) : False := by
    have t : D.Top (D.ht W.u) z := e ▸ h
    exact (lt_irrefl _) (D.lower_top t l)
  have b : D.Below (D.ht W.u) (D.mark W.t) := fun _ e => D.mark_lower _ _ (W.lt.le.trans e)
  rintro (e|e|e)
  · exact k _ (D.mark_lower _) e
  · exact k _ b e
  exact k _ (D.below_add (D.mark_lower _) b) e

theorem side_nz (W : Arm D j M p) : remRow D j M p ≠ 0 := by
  intro h
  have t := (arm_top W).2
  have e := congrArg (D.test (D.ht W.u)) h
  rw [map_zero] at e
  exact one_ne_zero (t.symm.trans e)

theorem upper_pair_off (reg : D.Regular) (hh : D.Distinct)
    (h : Higher D j M p) (ok : ¬fault D j M p) (B : Arm D j M p) :
    ¬pairForm (D.mark B.u) (D.mark B.t) (remRow D j M (!p)) := by
  rintro (e|e|e)
  · exact not_upper_mark reg hh h.top h.no h.high B e
  · exact ok ⟨B,.inl e⟩
  exact ok ⟨B,.inr (.inl e)⟩

theorem blocked_cross (reg : D.Regular) (hh : D.Distinct)
    (h : Higher D j M p) (ok : ¬fault D j M p) (B : Arm D j M p) (W : Arm D j M (!p))
    (bad : ¬possibleAcross B W) :
    ∃ v,pairForm (D.mark B.u) (D.mark B.t) v ∧
      pairForm (D.mark W.u) (D.mark W.t) (v + remRow D j M (!p)) :=
  blocked (side_nz W) (upper_pair_off reg hh h ok B) (lower_pair_off W) bad

theorem crossed_star (reg : D.Regular) (hh : D.Distinct)
    (h : Higher D j M p) (B C : Arm D j M p) (ne : B.t ≠ C.t)
    (eq : remRow D j M (!p) = D.mark B.u + (D.mark B.t + D.mark C.t)) : starShape D j := by
  have t := C.eq
  rw [C.same_top B,other_label hh B C ne] at t
  refine ⟨M,B.u,B.t,C.t,p,B.a,B.b,C.b,D.unique_top (D.height_top reg (hh.nz _)) h.top,
    B.lt,C.lt.trans_eq (congrArg D.ht (C.same_top B)),B.eq,t,?_⟩
  change remRow D j M (!p) = _
  rw [eq,double_mark hh B C ne,add_add_add_comm,D.mark_partner,D.mark_partner]

theorem high_not_star
    (h : Higher D j M p) (hi : 13/32 < tripleRate D j)
    (ns : band D j ≠ .star) : ¬starShape D j := by
  intro shape
  have mid : 3/8 < tripleRate D j := by linarith only [hi]
  apply ns
  simp only [band,not_le.mpr h.high,h.no,mid,shape,↓reduceIte]

theorem above_possible [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ)
    (h : Higher D j M p) (ok : ¬fault D j M p) (ns : ¬starShape D j)
    (B C : Arm D j M p) (W X : Arm D j M (!p)) (bc : B.t ≠ C.t) (wx : W.t ≠ X.t) :
    possibleAbove B C := by
  by_contra bad
  have no : ¬pairForm (D.mark B.u) (D.mark C.t) (remRow D j M (!p)) := by
    rw [B.same_top C];exact upper_pair_off reg hh h ok C
  have nd : ¬pairForm (D.mark B.t) (D.mark C.t) (remRow D j M (!p)) := by
    rintro (a|a|a)
    · exact ok ⟨B,.inl a⟩
    · exact ok ⟨C,.inl a⟩
    exact forbid_bc reg hh hg h.top h.low B C W X bc wx a
  have same : ¬pairForm (D.mark B.u) (D.mark B.u) (remRow D j M (!p)) := by
    rw [pairForm,double_zero]
    exact fun a => a.elim (not_upper_mark reg hh h.top h.no h.high B)
      (fun x => x.elim (not_upper_mark reg hh h.top h.no h.high B) (side_nz W))
  obtain ⟨v,a,r⟩ := blocked (side_nz W) same nd
    (fun ⟨x,on,m,_,z,t⟩ => bad ⟨x,on,m,z,t⟩)
  have k : v = D.mark B.u := by
    rcases a with eq|eq|eq
    · exact eq
    · exact eq
    rw [eq,double_zero,zero_add] at r
    exact (nd r).elim
  subst v
  rcases r with r|r|r
  · exact (upper_pair_off reg hh h ok B) (.inr (.inr ((cancel_left r.symm).symm.trans (add_comm _ _))))
  · exact no (.inr (.inr ((cancel_left r.symm).symm.trans (add_comm _ _))))
  apply ns
  apply crossed_star reg hh h B C bc
  rw [←r,←add_assoc,double_zero,zero_add]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.above_possible
