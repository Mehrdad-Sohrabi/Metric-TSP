import Reservations.TransferJointDone
import Reservations.PaperLowStage

/-!
# The represented higher mark at distinct tops

We orient both donors by mark top. The higher representative uses
the other slot of the paired index. The remaining slot w gives an
equation h_L = w + h_M at the lower endpoint.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k M : J} {q : D.SinglePair j} {a : A}


structure Frame (q : D.SinglePair j) where
  H : J
  L : J
  h : Bool
  l : Bool
  sides : (H = q.k ∧ L = q.i ∧ h = q.c ∧ l = q.b) ∨
    (H = q.i ∧ L = q.k ∧ h = q.b ∧ l = q.c)
  p : D.SinglePair H
  low : level D L < D.ht p.k
  pair : D.mark H = D.mark L + D.value p.k (!p.c)

theorem identify (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    {H L : J} {d : Bool}
    (e : D.mark H = D.mark L + D.value M d) (lt : level D L < level D H)
    (yes : D.Represented (D.mark H)) :
    ∃ p : D.SinglePair H, Z H = .single p ∧ level D L < D.ht p.k ∧
      D.mark H = D.mark L + D.value p.k (!p.c) := by
  have ht := strict_top reg hh e lt
  cases hp : Z H with
  | empty no => exact (no yes).elim
  | single p =>
    have same : p.k = M := D.inj ((D.unique_top
      (D.repr_top _ _ p.earlier (p.pair.trans (add_comm _ _)))
      (D.height_top reg (hh.nz H))).trans ht.symm)
    have ne : d ≠ p.c := by
      intro f
      have a := p.pair.symm.trans e
      rw [same,f] at a
      exact hh.sep _ _ _ (add_right_cancel a.symm)
    refine ⟨p,rfl,?_,?_⟩
    · rw [same,ht];exact lt
    rw [same,← bool_neP ne]
    exact e
  | double P =>
    have same : P.i = M := D.inj ((D.unique_top (D.repr_top _ _ P.lt P.left)
      (D.height_top reg (hh.nz H))).trans ht.symm)
    obtain ⟨k,t,_,a⟩ := P.rep_any d
    rw [same,e,add_comm] at a
    exact (hh.sep _ _ _ (add_left_cancel a)).elim

namespace Frame
variable (g : Frame q)

def w := D.value g.p.i g.p.b
def T := D.mark g.p.i
def v := D.value g.p.k (!g.p.c)

theorem sum : D.mark g.L = g.w + D.mark g.p.k := by
  have h := (cancel_right g.pair).symm
  rw [g.p.pair,add_assoc,D.partner] at h
  exact h

theorem identity : g.w + D.mark g.L = D.mark g.p.k := by
  rw [g.sum,← add_assoc,double_zero,zero_add]

theorem top : D.Top (D.ht g.p.k) (D.mark g.H) :=
  D.repr_top _ _ g.p.earlier (g.p.pair.trans (add_comm _ _))

theorem lower (reg : D.Regular) (hh : D.Distinct) :
    D.Below (D.ht g.p.k) (D.mark g.L) :=
  fun _ e => (D.height_top reg (hh.nz g.L)).1 _ (g.low.trans_le e)

theorem belowH : D.ht g.H < D.ht j := by
  rcases g.sides with h|h
  · rw [h.1];exact q.below
  rw [h.1];exact q.earlier.trans q.below

theorem belowL : D.ht g.L < D.ht j := by
  rcases g.sides with h|h
  · rw [h.2.1];exact q.earlier.trans q.below
  rw [h.2.1];exact q.below

theorem belowI [Fintype J] (reg : D.Regular) (hh : D.Distinct) : level D g.L < D.ht q.i := by
  rcases g.sides with h|h
  · rw [h.2.1];exact top_le reg hh _
  exact g.low.trans (g.p.below.trans_eq (congrArg D.ht h.1))

theorem diff (hh : D.Distinct) : g.p.k ≠ g.L := by
  intro h
  have e := g.pair
  rw [← h,add_comm,D.mark_partner] at e
  exact hh.sep _ _ _ e

theorem other (hh : D.Distinct) : g.p.i ≠ g.L := by
  intro h
  have e := g.identity
  rw [w,← h,D.mark_partner] at e
  exact hh.sep _ _ _ e.symm

theorem slotSide (hh : D.Distinct) : g.p.k ≠ q.i := by
  rcases g.sides with h|h
  · rw [← h.2.1];exact g.diff hh
  rw [← h.1]
  exact fun e => g.p.below.ne (congrArg D.ht e)

theorem belowK : D.ht g.p.k < D.ht q.k := by
  rcases g.sides with h|h
  · rw [← h.1];exact g.p.below
  exact (g.p.below.trans_eq (congrArg D.ht h.1)).trans q.earlier

theorem otherI (hh : D.Distinct) : g.p.i ≠ q.i := by
  rcases g.sides with h|h
  · rw [← h.2.1];exact g.other hh
  rw [← h.1]
  exact fun e => (g.p.earlier.trans g.p.below).ne (congrArg D.ht e)

theorem mark_top (reg : D.Regular) (hh : D.Distinct) : level D g.H = D.ht g.p.k :=
  D.unique_top (D.height_top reg (hh.nz g.H)) g.top

theorem slotBound (lt : D.ht q.i < D.ht g.p.k) : g.L = q.i ∧ g.H = q.k := by
  rcases g.sides with h | h
  · exact ⟨h.2.1,h.1⟩
  exact (lt.not_gt (g.p.below.trans_eq (congrArg D.ht h.1))).elim

end Frame

end Reservations.Selection.System.Transfer.Separate

#print axioms Reservations.Selection.System.Transfer.Separate.identify
