import Reservations.TransferSeparateOffer

/-!
# Distinct-top single lower panels

The lower rate uses quarter units and is valid for both single
layouts. A minorant in nine characters has conditional mean at least
one sixteenth, with no assumption on the dependence of the w-bit.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k M : J} {q : D.SinglePair j} {a : A}

def rateS (k : ℕ) : ℕ :=
  if k = 55 ∨ k = 66 ∨ k = 33 then 4 else
  if k = 16 ∨ k = 61 then 3 else if k = 44 then 2 else 0

def blockedS (k : ℕ) : Bool := paidPair (k/10) (k%10) && (2 < k/10 || 2 < k%10)

theorem blockedS_iff (k : ℕ) : blockedS k = true ↔ protectedPair 100 k := by
  norm_num [blockedS,protectedPair]

def chargeS (w c h k : F) (l r : Bool) :=
  let n := 10 * digit c h l + digit c k r
  Frame.rebate w true ((rateS n : ℝ)/4) (blockedS n)

def unitsS (w c h k : F) (l r : Bool) : ℤ :=
  let n := 10 * digit c h l + digit c k r
  if w = 0 then (if blockedS n then rateS n - (4:ℤ) else 0) else 2 * (rateS n : ℤ)

theorem charge_units (w c h k : F) (l r : Bool) :
    chargeS w c h k l r = (unitsS w c h k l r : ℝ)/8 := by
  unfold chargeS unitsS Frame.rebate
  dsimp only
  split_ifs <;> try contradiction
  all_goals push_cast <;> ring

def fourS (w c h k : F) :=
  let f := unitsS w c h k
  f true true + f false true + (f true false + f false false)

def minorS {V R : Type} [Add V] [Ring R] (f : V → R) (w c h k : V) :=
  512 + 335*f c + 335*f h + 335*f k - 207*f (c+h+k) - 798*f w -
    335*f (w+c) - 335*f (w+h) - 335*f (w+k) + 463*f (w+(c+h+k))

theorem finiteS : ∀ w c h k : F, minorS sign w c h k ≤ 256 * fourS w c h k := by
  decide +kernel

variable [Fintype J]
theorem Frame.single_bound (g : Frame q) (U : Window q) (p : D.SinglePair g.L) :
    1/16 ≤ U.mu (fun x _ =>
      let f := chargeS (x g.w) (x (D.value p.i p.b)) (x (D.mark p.i)) (x (D.mark p.k))
      1/2 * (1/2 * (f true true + f false true) + 1/2 * (f true false + f false false))) := by
  let c := D.value p.i p.b
  let h := D.mark p.i
  let k := D.mark p.k
  have top : D.ht p.k = level D g.L := D.unique_top
    (D.repr_top _ _ p.earlier (p.pair.trans (add_comm _ _))) (D.height_top U.reg (U.hh.nz _))
  have lc : D.Below (level D g.L) c := fun _ t => (D.top _ _).1 _ ((p.earlier.trans_eq top).trans_le t)
  have lh : D.Below (level D g.L) h := fun _ t => D.mark_lower _ _ ((p.earlier.trans_eq top).le.trans t)
  have lk : D.Below (level D g.L) k := fun _ t => D.mark_lower _ _ (top.le.trans t)
  have l3 := D.below_add (D.below_add lc lh) lk
  have nz : c ≠ 0 := by
    intro e
    have h := (D.top p.i p.b).2
    unfold c at e
    rw [e,map_zero] at h
    exact zero_ne_one h
  have n3 : c+h+k ≠ 0 := by
    rw [show c+h = D.value p.i (!p.b) from D.mark_partner _ _]
    exact fun e => U.hh.sep _ _ _ (add_left_cancel (e.trans (double_zero _).symm))
  have a0 := g.lowerZero U lc nz
  have a1 := g.lowerZero U lh (U.hh.nz _)
  have a2 := g.lowerZero U lk (U.hh.nz _)
  have a3 := g.lowerZero U l3 n3
  have a4 := g.zeroW U
  have a5 := g.addSlot U (p.earlier.trans_eq top) (b:=p.b) ⟨p.k,p.c,p.pair⟩
  have a6 := g.addMark U (p.earlier.trans_eq top).le
  have a7 := g.addMark U top.le
  have a8 := g.addW U l3
  let m : Draw J A := fun x _ => minorS (fun a => char a x) g.w c h k
  have mu : 512 ≤ U.mu m := by
    simp only [m,minorS,U.minus,U.plus,U.times,U.const]
    unfold Window.coeff at a0 a1 a2 a3 a4 a5 a6 a7 a8
    unfold c h k at *
    linarith
  refine le_trans (show 1/16 ≤ 1/8192 * U.mu m by linarith) ?_
  rw [← U.times]
  apply U.mono
  intro x s _
  have lift : m x s = ((minorS sign (x g.w) (x c) (x h) (x k) : ℤ) : ℝ) := by
    simp only [m,minorS]
    push_cast
    simp only [← map_add,sign_eq]
  have bound : m x s ≤ 256 * (fourS (x g.w) (x c) (x h) (x k) : ℝ) := by
    rw [lift]
    exact_mod_cast finiteS _ _ _ _
  simp only [charge_units]
  unfold fourS c h k at bound
  push_cast at bound
  linarith only [bound]

end Reservations.Selection.System.Transfer.Separate

#print axioms Reservations.Selection.System.Transfer.Separate.Frame.single_bound
