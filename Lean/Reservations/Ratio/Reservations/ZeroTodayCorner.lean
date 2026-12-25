import Reservations.ZeroTodayHighPair

/-!
# §13. Three forbidden configurations at the lower double

The first two pin opposite choices of a single slot. The third uses
the same seven points as the first, with three rows instead of two
obtained by projection.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M c f : J} {p a b : Bool} {d : J → Bool}

def withPin (D : System I J A) (d : J → Bool) (n : ℕ) (v z : A) :=
  D.IsoPresentAt d n z ∨ D.IsoPresentAt d n (z+v)

theorem pin_one [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) {n : ℕ} {v a b u : A}
    (ha : D.IsoLowSlot n a) (hb : D.IsoLowSlot n b) (hv : D.IsoLowSlot n v)
    (av : a ≠ v) (bv : b ≠ v) (ab : a ≠ b) (top : D.test n u = 1)
    (pr : D.IsoPresentAt d n u) (pab : withPin D d n v (a+b))
    (pa : withPin D d n v (a+u)) (pb : withPin D d n v (b+u))
    (all : withPin D d n v (a+b+u)) : False := by
  let T : Finset A := {v}
  let U := Submodule.span F (T : Set A)
  have occ (x) (h : x ∈ T) : x ≠ 0 ∧ D.IsoPresentAt d n x ∧ D.test n x = 0 := by
    have x' := mem_singleton.mp h
    rw [x']
    exact ⟨hv.nz,hv.present d,hv.off⟩
  have off {z : A} (nz : z ≠ 0) (ne : z ≠ v) : z ∉ U := by
    intro e
    obtain ⟨r,h⟩ := Submodule.mem_span_singleton.mp (show z ∈ Submodule.span F ({v} : Set A)
      by simpa [U,T] using e)
    rcases binary r with rfl|rfl
    · rw [zero_smul] at h;exact nz h.symm
    rw [one_smul] at h;exact ne h.symm
  have nab := off (show a+b ≠ 0 from fun e => ab (add_right_cancel (e.trans (double_zero _).symm)))
    (hv.no_sum hh ha hb).symm
  have mod {x} (h : withPin D d n v x) : D.IsoModAt d n U x :=
    h.elim (fun h => D.iso_actual_mod h) (fun h => D.iso_plus_mod h (Submodule.subset_span (by simp [T])))
  exact D.iso_no_seven hg top ha.off hb.off T occ (off ha.nz av) (off hb.nz bv) nab
    (D.iso_actual_mod (ha.present d)) (D.iso_actual_mod (hb.present d)) (D.iso_actual_mod pr)
    (mod pab) (mod pa) (mod pb) (mod all)

theorem first_corner [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) (W X : Arm D j M p) (wx : W.t ≠ X.t)
    (h₁ : D.IsoPresentAt d (D.ht W.u) (D.value W.u W.a + D.value W.t (!W.b)))
    (h₂ : withPin D d (D.ht W.u) (D.value W.t W.b) (D.value W.t (!W.b) + D.value X.t X.b))
    (h₃ : withPin D d (D.ht W.u) (D.value W.t W.b)
      (D.value W.t (!W.b) + D.value X.t X.b + D.value W.u W.a)) : False := by
  have hw : D.IsoLowSlot (D.ht W.u) (D.value W.t (!W.b)) := ⟨_,_,W.lt,rfl⟩
  have hx : D.IsoLowSlot (D.ht W.u) (D.value X.t X.b) :=
    ⟨_,_,X.lt.trans_eq (congrArg D.ht (X.same_top W)),rfl⟩
  have hv : D.IsoLowSlot (D.ht W.u) (D.value W.t W.b) := ⟨_,_,W.lt,rfl⟩
  refine pin_one hg hh hw hx hv (Isolated.separate hh _ _).symm
    (fun e => wx (D.slot_unique hh e).1.symm) (fun e => wx (D.slot_unique hh e).1)
    (D.top W.u W.a).2 (D.iso_slot_present d le_rfl _) h₂ (.inl (by rw [add_comm];exact h₁)) ?_ h₃
  right
  rw [add_right_comm,add_comm (D.value X.t _),←double_mark hh W X wx,add_comm,D.mark_partner]
  exact D.iso_slot_present d le_rfl _

theorem second_corner [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) (W X : Arm D j M p) (wx : W.t ≠ X.t)
    (h₁ : D.IsoPresentAt d (D.ht W.u) (remRow D j M p))
    (h₂ : D.IsoPresentAt d (D.ht W.u) (D.value W.t W.b + D.value X.t X.b + D.value W.t (!W.b)))
    (h₃ : D.IsoPresentAt d (D.ht W.u) (D.value X.t X.b + D.value W.u W.a + D.value W.t (!W.b))) :
    False := by
  have hw : D.IsoLowSlot (D.ht W.u) (D.value W.t W.b) := ⟨_,_,W.lt,rfl⟩
  have hx : D.IsoLowSlot (D.ht W.u) (D.value X.t X.b) :=
    ⟨_,_,X.lt.trans_eq (congrArg D.ht (X.same_top W)),rfl⟩
  have hv : D.IsoLowSlot (D.ht W.u) (D.value W.t (!W.b)) := ⟨_,_,W.lt,rfl⟩
  refine pin_one hg hh hw hx hv (Isolated.separate hh _ _)
    (fun e => wx (D.slot_unique hh e).1.symm) (fun e => wx (D.slot_unique hh e).1)
    (D.top W.u W.a).2 (D.iso_slot_present d le_rfl _) (.inr h₂)
      (.inl (by rw [add_comm,←W.eq];exact h₁)) (.inr h₃) ?_
  left
  rw [←double_mark hh W X wx,add_comm,D.mark_partner]
  exact D.iso_slot_present d le_rfl _


theorem third_corner [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) (W X : Arm D j M p) (wx : W.t ≠ X.t)
    (h₁ : D.IsoPresentAt d (D.ht W.u) (D.value W.u W.a + D.value W.t (!W.b)))
    (h₂ : D.IsoPresentAt d (D.ht W.u) (D.value W.u (!W.a) + D.value W.t (!W.b)))
    (h₃ : D.IsoPresentAt d (D.ht W.u)
      (D.value W.u (!W.a) + D.value W.t (!W.b) + remRow D j M p)) :
    False := by
  have eq : D.value W.u (!W.a) + D.value W.t (!W.b) + remRow D j M p =
      D.value W.t (!W.b) + D.value X.t X.b := by
    have e := congrArg (D.value W.u (!W.a) + D.value W.t (!W.b) + ·) W.eq
    refine e.trans ?_
    rw [add_add_add_comm,add_comm (D.value W.u _),D.partner,double_mark hh W X wx,
      add_comm _ (D.value W.t W.b),add_add_add_comm,double_zero,zero_add,add_comm]
  have e : D.value W.u (!W.a) + D.value W.t (!W.b) =
      D.value W.t (!W.b) + D.value X.t X.b + D.value W.u W.a + D.value W.t W.b := by
    rw [←D.mark_partner,double_mark hh W X wx];ac_rfl
  exact first_corner hg hh W X wx h₁ (.inl (eq ▸ h₃)) (.inr (e ▸ h₂))

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.third_corner
