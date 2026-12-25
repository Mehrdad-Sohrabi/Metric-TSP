import Reservations.TransferSeparatePay

/-!
# Three-bit law for a type-zero lower donor at distinct tops

Take a lower slot test and its owner mark. The window law
annihilates their characters and their translates by w.
This applies both to a ticket away from w and to the two residual
rows at a marked top.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j i k M : J} {q : D.SinglePair j} {u v : A}

theorem positive_bit (w : A) (x : Mask A) : ind (x w ≠ 0) = (1 - char w x)/2 := by
  rcases binary (x w) with e|e <;> norm_num [ind,char,e]

namespace Frame
variable (g : Frame q) (U : Window q)

theorem positive_mass : U.mu (fun x _ => ind (x g.w ≠ 0)) = 1/2 := by
  simp_rw [positive_bit,div_eq_inv_mul]
  rw [U.times,U.minus,U.const]
  rw [show U.mu (fun x _ => char g.w x) = 0 from g.zeroW U]
  norm_num

theorem lower_mask (lu : D.Below (level D g.L) u) (lv : D.Below (level D g.L) v)
    (nu : u ≠ 0) (nv : v ≠ 0) (nuv : u+v ≠ 0)
    (wu : U.coeff (g.w+u) = 0) (wv : U.coeff (g.w+v) = 0)
    (wuv : U.coeff (g.w+(u+v)) = 0) :
    U.mu (fun x _ => ind (x g.w ≠ 0) * ind (x u = 0 ∧ x v = 0)) = 1/8 := by
  have e (x : Mask A) :
      ind (x g.w ≠ 0) * ind (x u = 0 ∧ x v = 0) =
        (1/8) * ((1 + char u x + char v x + char (u+v) x) -
          (char g.w x + char (g.w+u) x + char (g.w+v) x + char (g.w+(u+v)) x)) := by
    rw [positive_bit,ind_and]
    change _ * (miss u x * miss v x) = _
    rw [miss_char,miss_char]
    simp only [char_add]
    ring
  simp only [e,U.times,U.minus,U.plus,U.const]
  have cu := g.lowerZero U lu nu
  have cv := g.lowerZero U lv nv
  have cuv := g.lowerZero U (D.below_add lu lv) nuv
  have cw := g.zeroW U
  unfold Window.coeff at cu cv cuv cw wu wv wuv
  rw [cu,cv,cuv,cw,wu,wv,wuv]
  norm_num

theorem ticket_mask (lt : D.ht i < level D g.L) (other : i ≠ g.p.i) (b : Bool) :
    U.mu (fun x _ => ind (x g.w ≠ 0) *
      ind (x (D.value i b) = 0 ∧ x (D.mark i) = 0)) = 1/8 := by
  have tr (d : Bool) : U.coeff (g.w+D.value i d) = 0 :=
    g.extraZero U (below_of_top_lt (D.top i d) lt)
      (fun e => other (D.slot_unique U.hh e).1) (U.hh.sep _ _ _).symm
  refine g.lower_mask U (below_of_top_lt (D.top i b) lt)
    (fun n hn => D.mark_lower i n (lt.le.trans hn))
    (D.value_nonzero _ _) (U.hh.nz _) ?_ (tr b) (g.addMark U lt.le) ?_
  · rw [D.mark_partner]
    exact D.value_nonzero _ _
  rw [D.mark_partner]
  exact tr _

theorem ticket_positive (lt : D.ht i < level D g.L) (other : i ≠ g.p.i) (b : Bool) :
    U.mu (fun x s => ind (x g.w ≠ 0) * ind (D.PositiveC x s i b)) = 1/16 := by
  let Y : Draw J A := fun x s => ind (x g.w ≠ 0) * ind (D.PositiveC x s i b)
  have eq : avg i b Y = fun x (_ : J → Bool) =>
      1/2 * (ind (x g.w ≠ 0) * ind (x (D.value i b) = 0 ∧ x (D.mark i) = 0)) := by
    funext x s
    simp only [avg,Y,PositiveC,writeBit,↓reduceIte]
    cases b <;> simp [ind,and_comm]
  have free := freeBelow (lt.trans (g.belowI U.reg U.hh))
  change U.mu Y = _
  rw [←U.average free b,eq,U.times,g.ticket_mask U lt other]
  norm_num

end Frame
end Reservations.Selection.System.Transfer.Separate
