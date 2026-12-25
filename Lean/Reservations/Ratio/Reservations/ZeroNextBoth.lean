import Reservations.ZeroNextPin

/-!
# §13. A single costly incidence in the shift by both marks

When both upper slots lead to represented neighbors, contracting
the second companion f produces seven points. These are c, u, u′,
p, p+c, p+u, and the mark of the owner. This rules out the pair
before computing any lower-orientation discounts.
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
    (hg : Represents l D.raw univ) (ex : TopExclusion D)
include reg hh hg

theorem both_forbidden (h : Higher D j M p) (B C : Arm D j M p) (bc : B.t ≠ C.t)
    {w : J} (e : siteEdge D k j (upperSlot B)) (e' : siteEdge D w j (lowerSlot B)) : False := by
  let a := D.value B.t B.b
  let b := D.value B.u B.a
  let f := D.value C.t C.b
  let P := D.value M p
  let δ : J → Bool := fun _ => false
  have u := arm_lt h.top B
  have fc : D.ht C.t < D.ht B.u := C.lt.trans_eq (congrArg D.ht (C.same_top B))
  have ha : D.IsoLowSlot (D.ht M) a := ⟨_,_,B.lt.trans u,rfl⟩
  have hb : D.IsoLowSlot (D.ht M) b := ⟨_,_,u,rfl⟩
  have hf : D.IsoLowSlot (D.ht M) f := ⟨_,_,fc.trans u,rfl⟩
  have atLevel {y : J} {r : J × Bool} (e : siteEdge D y j r) :
      D.IsoPresentAt δ (D.ht M) (D.mark y) := by
    have s : D.ht M = level D y :=
      (D.unique_top h.top (D.height_top reg (hh.nz _))).trans e.1
    have ty : D.Top (D.ht M) (D.mark y) := by rw [s];exact D.height_top reg (hh.nz _)
    exact D.iso_mark_present δ (D.lower_top ty (D.mark_lower y)) ty.1
  have owner : D.mark j = a+b+P := by
    have e : D.mark j + P = b+a := B.eq
    rw [add_comm a b,←e,add_assoc,double_zero,add_zero]
  have upper : D.mark k = a+P := by
    have r : D.mark k = D.mark j + b := e.2
    rw [r,owner,add_right_comm,add_assoc a b,double_zero,add_zero]
  have lower : D.mark w = b+P := by
    have r : D.mark w = D.mark j + a := e'.2
    rw [r,owner,add_right_comm,add_right_comm a b,double_zero,zero_add]
  have pin : a+b+f = D.value B.u (!B.a) := by
    have mark : D.mark B.u = a+f := double_mark hh B C bc
    rw [add_comm a b,add_assoc,←mark]
    exact D.mark_partner _ _
  refine pin_one hg hh ha hb hf (fun z => bc (D.slot_unique hh z).1)
    (fun z => ht_ne fc (D.slot_unique hh z).1.symm)
    (fun z => ht_ne B.lt (D.slot_unique hh z).1)
    (D.top M p).2 (D.iso_slot_present δ le_rfl _) (.inr ?_) (.inl ?_) (.inl ?_) (.inl ?_)
  · rw [pin];exact D.iso_slot_present δ u.le _
  · rw [←upper];exact atLevel e
  · rw [←lower];exact atLevel e'
  rw [←owner];exact D.iso_mark_present δ (D.lower_top h.top (D.mark_lower _)) h.top.1

include ex

theorem both_budget (h : Higher D j M p) {B : Arm D j M p}
    (s : bothShift B) : budgetAt Z j := by
  have n : inactive B := .inr s
  obtain ⟨C,bc⟩ := extra_arm hh B (inactive_data reg hh h n).2.1
  apply inactive_budget reg hh hg ex h n
  rintro k w ⟨one,r,a,x⟩ ⟨one',t,b,y⟩
  have sh : shiftedArm B := .inr (.inl s)
  rcases excess_shift hh reg ex h sh a one x with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
    rcases excess_shift hh reg ex h sh b one' y with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact hh.inj (a.2.2.2.trans b.2.2.2.symm)
  · exact (both_forbidden reg hh hg h B C bc a.2.2 b.2.2).elim
  · exact (both_forbidden reg hh hg h B C bc b.2.2 a.2.2).elim
  exact hh.inj (a.2.2.2.trans b.2.2.2.symm)

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.both_budget
