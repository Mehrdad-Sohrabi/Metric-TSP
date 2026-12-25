import Reservations.TransferSeparateUnits

/-!
# Four-sign average for a double lower panel

The auxiliary slot cannot share the upper pivot. If its owner is
one of the two residual owners, it is the partner of that slot and
its sign is determined. The alignment test records both bit equations.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k M : J} {q : D.SinglePair j} {a : A}

variable [Fintype J]
namespace Frame
variable (g : Frame q) (p : D.Doubled g.L) (hh : D.Distinct)

include hh in
theorem cannot_hit {k : J} {b : Bool} (e : ∃ i d, D.mark g.L = D.value k b + D.value i d) :
    g.w ≠ D.value k b := by
  obtain ⟨i,d,h⟩ := e
  intro a
  have f := g.identity
  rw [h,a,← add_assoc,double_zero,zero_add] at f
  exact hh.sep _ _ _ f.symm

include hh in
theorem outside : g.p.i ≠ p.i := by
  intro eq
  by_cases b : g.p.b = p.d
  · exact g.cannot_hit hh (k:=p.i) (b:=p.d) ⟨p.k,p.b,p.left⟩ (by rw [w,eq,b])
  exact g.cannot_hit hh (k:=p.i) (b:=!p.d) ⟨p.l,p.c,p.right⟩ (by rw [w,eq,bool_neP b])

include hh in
theorem leftBit (e : g.p.i = p.k) : g.p.b = !p.b := by
  apply bool_neP
  intro b
  exact g.cannot_hit hh (k:=p.k) (b:=p.b) ⟨p.i,p.d,p.left.trans (add_comm _ _)⟩ (by rw [w,e,b])

include hh in
theorem rightBit (e : g.p.i = p.l) : g.p.b = !p.c := by
  apply bool_neP
  intro b
  exact g.cannot_hit hh (k:=p.l) (b:=p.c) ⟨p.i,!p.d,p.right.trans (add_comm _ _)⟩ (by rw [w,e,b])

include hh in
theorem sync (x : Mask A) : aligned (g.mode p) ((g.rows p).bits x) = true := by
  by_cases e : g.p.i = p.k
  · have a : g.w = D.value p.k p.b + D.mark p.k := by rw [w,e,g.leftBit p hh e,D.mark_partner]
    simp [mode,e,aligned,Rows.bits,rows,a,T]
  by_cases b : g.p.i = p.l
  · have a : g.w = D.value p.l p.c + D.mark p.l := by rw [w,b,g.rightBit p hh b,D.mark_partner]
    have n := p.ne.symm
    simp [mode,b,n,aligned,Rows.bits,rows,a,T]
  simp [mode,e,b,aligned]

def income (R : ℕ → ℕ) : Draw J A := fun x s =>
  let key := dKey (x (D.value p.k p.b)) (x (D.value p.l p.c))
    (x (D.mark p.k)) (x (D.mark p.l)) (decide (s p.i = p.d))
    (decide (s p.k = p.b)) (decide (s p.l = p.c))
  rebate (x g.w) (decide (g.win x s)) ((R key:ℝ)/1024) (doubleCovered key)

include hh in
theorem forced (x : Mask A) (s : J → Bool) (v l r a : Bool) (R : ℕ → ℕ) :
    g.income p R x (writeBit p.i p.d v (writeBit p.k p.b l
      (writeBit p.l p.c r (writeBit g.p.i g.p.b a s)))) =
    (units R (g.mode p) ((g.rows p).bits x) v l r a : ℝ)/2048 := by
  have u : p.k ≠ p.i := fun e => p.lt.ne (congrArg D.ht e)
  have f : p.l ≠ p.i := fun e => p.lt'.ne (congrArg D.ht e)
  rw [← charge_units_double]
  let B := writeBit p.k p.b l (writeBit p.l p.c r (writeBit g.p.i g.p.b a s))
  have b : decide (B g.p.i = g.p.b) = (g.mode p).forced l r a := by
    by_cases e : g.p.i = p.k
    · have h := g.leftBit p hh e
      simp only [B,mode,ite_eq_left e,Mode.forced,e,h,readOpposite,↓reduceIte]
    by_cases t : g.p.i = p.l
    · have h := g.rightBit p hh t
      simp only [B,mode,ite_eq_right e,ite_eq_left t,Mode.forced,readOther e]
      rw [t,h,readOpposite]
    simp only [B,mode,ite_eq_right e,ite_eq_right t,Mode.forced,readOther e,readOther t,readBit]
  have m : (g.mode p).forced l r a = true ↔ B g.p.i = g.p.b := by rw [← b,decide_eq_true_eq]
  simp only [income,charge,rows,Rows.bits,win,readOther u,readOther f,readOther (g.outside p hh),
    readBit,readOther p.ne.symm,m,B]

theorem pivot (U : Window q) : D.ht p.i = level D g.L :=
  D.unique_top (D.repr_top _ _ p.lt p.left) (D.height_top U.reg (U.hh.nz _))

theorem sum_income (U : Window q) (R : ℕ → ℕ) :
    U.mu (g.income p R) = 1/32768 * U.mu
      (fun x _ => (sixteen R (g.mode p) ((g.rows p).bits x) : ℝ)) := by
  have low := (g.pivot p U).trans_lt (g.belowI U.reg U.hh)
  have e : avg g.p.i g.p.b (avg p.l p.c (avg p.k p.b (avg p.i p.d (g.income p R)))) =
      fun x _ => 1/32768 * (sixteen R (g.mode p) ((g.rows p).bits x) : ℝ) := by
    funext x s
    simp only [avg,g.forced p U.hh,sixteen,bothI,Int.cast_add]
    ring
  rw [← U.times,← e,U.average (g.freeLower U.hh),U.average (freeBelow (p.lt'.trans low)),
    U.average (freeBelow (p.lt.trans low)),U.average (freeBelow low)]

end Frame

end Reservations.Selection.System.Transfer.Separate

#print axioms Reservations.Selection.System.Transfer.Separate.Frame.sum_income
