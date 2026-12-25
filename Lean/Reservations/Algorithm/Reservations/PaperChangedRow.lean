import Reservations.PaperForbidden

/-!
# Changing a single deletion in the supplementary projection, §13

Pin the lower slot of a changed row together with one summand of
the lower mark. The other summand supplies the mark in the quotient.
Unless the changed slot is the supplementary test, the seven rows
would form a forbidden plane.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open Cover.CycleTree (Represents)
open scoped Classical
set_option maxHeartbeats 1900000
variable {I J A V : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def LowSlot (k : ℕ) (a : A) : Prop := ∃ j e, D.ht j < k ∧ a = D.value j e

namespace LowSlot
variable {D} {k : ℕ} {a b c : A} (h : D.LowSlot k a)
include h

theorem nz : a ≠ 0 := by
  obtain ⟨j,e,_,rfl⟩ := h
  exact D.slot_neP _ _

theorem off : D.test k a = 0 := by
  obtain ⟨j,e,lt,rfl⟩ := h
  exact (D.top j e).1 _ lt

theorem before {l : ℕ} (le : k ≤ l) : D.LowSlot l a := by
  obtain ⟨j,e,lt,rfl⟩ := h
  exact ⟨j,e,lt.trans_le le,rfl⟩

theorem present (d : J → Bool) : D.PresentAt d k a := by
  obtain ⟨j,e,lt,rfl⟩ := h
  exact D.slot_present d lt.le e

theorem nonslot {x : A} (ns : D.Nonslot x) : x ≠ a := by
  obtain ⟨j,e,_,rfl⟩ := h
  exact ns j e

theorem no_sum (hh : D.Distinct) (hb : D.LowSlot k b) (hc : D.LowSlot k c) :
    a ≠ b+c := by
  obtain ⟨j,e,_,rfl⟩ := h
  obtain ⟨l,f,_,rfl⟩ := hb
  obtain ⟨m,g,_,rfl⟩ := hc
  exact Ne.symm (D.two_slots_neP hh l m j f g e)

end LowSlot

theorem pin_choice (hh : D.Distinct) {k : J} (rep : D.Represented (D.mark k)) (x : A) :
    ∃ y z, D.LowSlot (D.ht k) y ∧ D.LowSlot (D.ht k) z ∧
      D.mark k = y + z ∧ z ≠ x := by
  obtain ⟨m,a,u,v,am,eq⟩ := rep
  have mk := D.lower_top (D.repr_top u v am eq) (D.mark_lower k)
  have hm : D.LowSlot (D.ht k) (D.value m u) := ⟨m,u,mk,rfl⟩
  have ha : D.LowSlot (D.ht k) (D.value a v) := ⟨a,v,am.trans mk,rfl⟩
  by_cases same : D.value a v = x
  · refine ⟨_,_,ha,hm,eq.trans (add_comm _ _),?_⟩
    intro e
    exact hh.nz k (by rw [eq,e,same,double_zero])
  exact ⟨_,_,hm,ha,eq,same⟩

variable [Fintype I]

theorem changed_impossible {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) {d : J → Bool} {k : J} (e : Bool) {b x : A}
    (hb : D.LowSlot (D.ht k) b) (hx : D.LowSlot (D.ht k) x) (ne : b ≠ x)
    (rep : D.Represented (D.mark k)) (ns : D.Nonslot (b + D.mark k))
    (nz : b + D.mark k ≠ 0) (old : D.PresentAt d (D.ht k) (b + D.mark k))
    (target : D.PresentAt d (D.ht k) (b + D.mark k + D.value k e))
    (changed : D.PresentAt d (D.ht k) (b + D.value k e + x)) : False := by
  obtain ⟨y,z,hy,hz,eq,zx⟩ := D.pin_choice hh rep x
  let T : Finset A := {x,y}
  let W := Submodule.span F (T : Set A)
  have wx : x ∈ W := Submodule.subset_span (mem_insert_self _ _)
  have wy : y ∈ W := Submodule.subset_span (mem_insert_of_mem (mem_singleton_self _))
  have generated (t) (ht : t ∈ T) : t ≠ 0 ∧ D.PresentAt d (D.ht k) t ∧ D.test (D.ht k) t = 0 := by
    have low : D.LowSlot (D.ht k) t := by
      simp only [T,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact hx
      exact hy
    exact ⟨low.nz,low.present d,low.off⟩
  have by' : b ≠ y := by
    intro h
    exact hz.nonslot ns (by rw [h,eq,←add_assoc,double_zero,zero_add])
  have n1 : b ∉ W := by
    simp only [W,T,Finset.coe_insert,Finset.coe_singleton]
    exact skip_pair hb.nz ne by' (hb.no_sum hh hx hy)
  have n2 : D.mark k ∉ W := by
    simp only [W,T,Finset.coe_insert,Finset.coe_singleton]
    refine skip_pair (hh.nz k) (hx.nonslot (hh.sep k)) (hy.nonslot (hh.sep k)) ?_
    intro f
    rw [eq,add_comm x] at f
    exact zx (add_left_cancel f)
  have n3 : b + D.mark k ∉ W := by
    simp only [W,T,Finset.coe_insert,Finset.coe_singleton]
    refine skip_pair nz (hx.nonslot ns) (hy.nonslot ns) ?_
    intro f
    rw [eq,add_comm y z,←add_assoc] at f
    exact hx.no_sum hh hb hz (add_right_cancel f).symm
  apply D.no_seven hg (D.top k e).2 hb.off (D.mark_lower k _ le_rfl) T generated n1 n2 n3
  · exact D.actual_mod (hb.present d)
  · rw [eq,add_comm]
    exact ⟨z,hz.present d,by
      have hit : W.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero W).mpr wy
      change W.mkQ z = W.mkQ (z+y)
      rw [map_add,hit,add_zero]⟩
  · exact D.actual_mod (D.slot_present d le_rfl e)
  · exact D.actual_mod old
  · exact D.plus_mod changed wx
  · have partner : D.mark k + D.value k e = D.value k (!e) := by
      rw [←D.partner k e,add_right_comm,double_zero,zero_add]
    rw [partner]
    exact D.actual_mod (D.slot_present d le_rfl (!e))
  exact D.actual_mod target

end Reservations.Selection.System
