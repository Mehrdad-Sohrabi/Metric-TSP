import Reservations.TransferJointMoments

/-!
# A lower Walsh estimate for the paired donors

The only characters with negative coefficients in the four minorants
come from the seven rows below. They all vanish under the two mark
equations, subject only to the indicated distinct-owner tests.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Joint.Frame
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j} (g : Frame q) (reg : D.Regular) (hh : D.Distinct)

include reg hh

theorem zeroZH : slice q (char (g.z+g.H)) = 0 := by
  apply g.vanishes reg (D.below_add g.lowZ g.lowH)
  · intro h
    exact hh.sep _ _ _ (add_left_cancel (h.trans (double_zero _).symm))
  intro h
  have e := g.sum
  rw [add_assoc,add_comm _ g.v,cancel_left h.symm,c,H,D.mark_partner] at e
  exact hh.sep _ _ _ e

theorem zeroCK : slice q (char (g.c+g.K)) = 0 := by
  apply g.vanishes reg (D.below_add g.lowC g.lowK)
  · intro h
    exact hh.sep _ _ _ (add_left_cancel (h.trans (double_zero _).symm))
  intro h
  have e := g.sum
  rw [add_comm g.c,add_assoc,add_comm _ g.v,cancel_left h.symm,z,K,D.mark_partner] at e
  exact hh.sep _ _ _ e

theorem zeroCZH (ne : g.p.i ≠ g.r.i) : slice q (char (g.c+g.z+g.H)) = 0 := by
  refine g.vanishes reg (D.below_add (D.below_add g.lowC g.lowZ) g.lowH) ?_ ?_
  · rw [add_comm g.c,add_assoc,c,H,D.mark_partner]
    intro eq
    exact ne (D.slot_unique hh (add_left_cancel (eq.trans (double_zero _).symm))).1
  rw [add_comm g.c,add_assoc,c,H,D.mark_partner]
  exact slot_add_slot_ne hh _ _ _ _ _ _

theorem zeroCZK (ne : g.p.i ≠ g.r.i) : slice q (char (g.c+g.z+g.K)) = 0 := by
  refine g.vanishes reg (D.below_add (D.below_add g.lowC g.lowZ) g.lowK) ?_ ?_
  · rw [add_assoc,z,K,D.mark_partner]
    intro eq
    exact ne (D.slot_unique hh (add_left_cancel (eq.trans (double_zero _).symm))).1.symm
  rw [add_assoc,z,K,D.mark_partner]
  exact slot_add_slot_ne hh _ _ _ _ _ _

theorem zeroCZT : slice q (char (g.c+g.z+g.T)) = 0 := by
  refine g.vanishes reg (D.below_add (D.below_add g.lowC g.lowZ) g.lowT) ?_ ?_
  · intro h
    have e := g.sum
    rw [add_right_cancel (h.trans (double_zero g.T).symm),add_comm,T,v,D.mark_partner] at e
    exact hh.sep _ _ _ e
  intro h
  have e := g.sum
  rw [add_comm _ g.v,cancel_left h.symm] at e
  exact g.short.ne (congrArg D.ht (hh.inj e).symm)

theorem zeroHT (ne : g.M ≠ g.p.i) : slice q (char (g.H+g.T)) = 0 := by
  refine g.vanishes reg (D.below_add g.lowH g.lowT) ?_ ?_
  · intro h
    exact ne (hh.inj (add_left_cancel (h.trans (double_zero _).symm)))
  intro h
  exact hh.sep _ _ _ ((cancel_right h.symm).symm.trans (D.mark_partner g.M g.d))

theorem zeroKT (ne : g.M ≠ g.r.i) : slice q (char (g.K+g.T)) = 0 := by
  refine g.vanishes reg (D.below_add g.lowK g.lowT) ?_ ?_
  · intro h
    exact ne (hh.inj (add_left_cancel (h.trans (double_zero _).symm)))
  intro h
  exact hh.sep _ _ _ ((cancel_right h.symm).symm.trans (D.mark_partner g.M g.d))

def quota : ℝ := if g.pattern = .cz then 224 else 272

theorem certified : g.quota / 4 ≤
    slice q (fun x => poly g.pattern (fun a => char a x) g.c g.z g.H g.K g.T) := by
  have cv := g.pos reg g.lowC
  have zv := g.pos reg g.lowZ
  have hv := g.pos reg g.lowH
  have kv := g.pos reg g.lowK
  have tv := g.pos reg g.lowT
  have cz := g.pos reg (D.below_add g.lowC g.lowZ)
  unfold quota
  by_cases e : g.p.i = g.r.i
  · rw [show g.pattern = .cz from ite_eq_left e,ite_eq_left rfl]
    simp only [poly,slice_add,slice_sub,slice_mul,slice_const reg hh,g.zeroCZT reg hh]
    linarith
  by_cases f : g.M = g.p.i
  · rw [show g.pattern = .bc from by simp [pattern,e,f],ite_eq_right (by decide)]
    simp only [poly,slice_add,slice_sub,slice_mul,slice_const reg hh,g.zeroCK reg hh]
    linarith
  by_cases h : g.M = g.r.i
  · rw [show g.pattern = .bz from by simp [pattern,e,Ne.symm e,h],ite_eq_right (by decide)]
    simp only [poly,slice_add,slice_sub,slice_mul,slice_const reg hh,g.zeroZH reg hh]
    linarith
  rw [show g.pattern = .apart from by simp [pattern,e,f,h],ite_eq_right (by decide)]
  simp only [poly,slice_add,slice_sub,slice_mul,slice_const reg hh,g.zeroZH reg hh,
    g.zeroCK reg hh,g.zeroCZH reg hh e,g.zeroCZK reg hh e,g.zeroCZT reg hh,
    g.zeroHT reg hh f,g.zeroKT reg hh h]
  linarith [g.pos reg (D.below_add g.lowC g.lowH),g.pos reg (D.below_add g.lowZ g.lowK),
    g.pos reg (D.below_add (D.below_add g.lowC g.lowH) g.lowK),
    g.pos reg (D.below_add (D.below_add g.lowZ g.lowH) g.lowK),
    g.pos reg (D.below_add (D.below_add g.lowZ g.lowH) g.lowT),
    g.pos reg (D.below_add (D.below_add g.lowC g.lowK) g.lowT)]

end Reservations.Selection.System.Transfer.Joint.Frame
#print axioms Reservations.Selection.System.Transfer.Joint.Frame.certified
