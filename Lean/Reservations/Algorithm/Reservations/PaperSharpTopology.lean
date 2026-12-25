import Reservations.PaperSharpZAll

/-!
# Distinct marked tops and a slot sum in §13

The XOR obstructions are ruled out by the slot-sum condition for
both the representation witnesses and the two forced lower slots.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1500000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem separated_pair (hh : D.Distinct) (g : D.Regular) {i k : J}
    (slot : ∃ t e, D.mark i + D.mark k = D.value t e)
    (diff : D.height (D.mark i) ≠ D.height (D.mark k)) : D.NoComplement i k := by
  obtain ⟨t,e,ht⟩ := slot
  intro m a u v am rep
  have eq : D.mark i + (D.mark m + D.mark a) = D.value m (!u) + D.value a (!v) := by
    rw [rep,add_add_add_comm,← D.partner m u,← D.partner a v,← add_assoc (D.value m u),
      double_zero,zero_add,← add_assoc (D.value a v),double_zero,zero_add]
  constructor
  · intro f
    rw [f,ht] at eq
    exact D.two_slots_neP hh m a t (!u) (!v) e eq.symm
  intro f
  rw [f,←add_assoc,double_zero,zero_add] at eq
  have h1 := D.unique_top (D.repr_top u v am rep) (D.height_top g (hh.nz i))
  have h2 := D.unique_top (D.repr_top (!u) (!v) am eq) (D.height_top g (hh.nz k))
  exact diff (h1.symm.trans h2)

theorem separated_forced (hh : D.Distinct) (g : D.Regular) {i k : J}
    (slot : ∃ t e, D.mark i + D.mark k = D.value t e)
    (diff : D.height (D.mark i) ≠ D.height (D.mark k)) : D.NoLowerPair i k := by
  obtain ⟨t,e,ht⟩ := slot
  intro p
  have top := D.repr_top p.d p.b p.lt p.left
  have htop := D.height_top g (hh.nz i)
  have ktop := D.height_top g (hh.nz k)
  have hm := D.unique_top top htop
  have lb : D.Below (D.ht p.i) (D.mark p.k + D.mark p.l) :=
    D.below_add (fun l h => D.mark_lower p.k l (p.lt.le.trans h))
      (fun l h => D.mark_lower p.l l (p.lt'.le.trans h))
  constructor
  · intro eq
    rw [←eq] at ht
    have h := D.top_add_belowP top lb
    rw [ht] at h
    obtain rfl := D.inj (D.unique_top (D.top t e) h)
    by_cases left : e = p.d
    · rw [left,p.left,add_assoc] at ht
      have z := add_left_cancel (ht.trans (add_zero _).symm)
      rw [←add_assoc,←D.partner p.k p.b,←add_assoc,double_zero,zero_add] at z
      exact hh.sep p.l p.k (!p.b) (by rw [←zero_add (D.mark p.l),←z,add_assoc,double_zero,add_zero])
    rw [bool_neP left,p.right,add_assoc] at ht
    have z := add_left_cancel (ht.trans (add_zero _).symm)
    rw [add_comm (D.mark p.k),←add_assoc,←D.partner p.l p.c,←add_assoc,double_zero,zero_add] at z
    exact hh.sep p.k p.l (!p.c) (by rw [←zero_add (D.mark p.k),←z,add_assoc,double_zero,add_zero])
  intro eq
  rw [eq] at lb
  rcases lt_or_gt_of_ne diff with hi|hi
  · exact one_ne_zero ((D.top_add_lt htop ktop hi).2.symm.trans (lb _ (by omega)))
  rw [add_comm] at lb
  exact one_ne_zero ((D.top_add_lt ktop htop hi).2.symm.trans (lb _ hm.le))

end Reservations.Selection.System
