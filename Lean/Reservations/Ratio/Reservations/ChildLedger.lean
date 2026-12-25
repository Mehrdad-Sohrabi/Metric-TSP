import Reservations.DoublePayment

/-!
# Paying a double-representation cut from two verified table entries

The two tests use the same threshold. The only information shared by
the tests is the child key, the parent kind and the two history symbols.
-/
noncomputable section
namespace Reservations.Selection
open Finset Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 850000

theorem debit_sum (c : Cell) (n : Bool) (a b : Fin 3) :
    debit c n false a b + debit c n true a b =
      c.left + c.right + (bump c a b : Int) := by
  cases n <;> simp [debit,Cell.neg,Cell.pos] <;> ring

theorem linked_payment {L i : ℕ} {c : Cell} {p : Cell}
    {k l : ℕ} {n r nc : Bool}
    (lo : 300 ≤ L) (hi : L < 340)
    (act : i ≠ 0) (ok : checkOwnSum L i c = true)
    (empty : L/10%10 ≠ 3 → p.history = [])
    (u a b : Fin 3)
    (pay : checkPayment k n r p l (threshold (L/10%10) c.key) (L/10%10) u.val = true)
    (active : paidPair (ownLabel k n r) l = true) :
    unit ≤ debit c nc false u a + debit c nc true u a +
      parentValue k n r p a b + floorOf l := by
  obtain ⟨t,hq,hv⟩ := parent_threshold empty pay active a b
  have child := child_threshold lo hi act ok u a hq
  rw [debit_sum]
  omega

def readPair (L : ℕ) (p : Cell) (s : Bool) :=
  if L/100 == 3 && !s then p.key/100 else p.key%100

def childKey (L i : ℕ) (n : Bool) (p : Cell) (s f : Bool) :=
  1000*ownLabel i n f + 100*(readPair L p s / 10) +
    10*ownLabel i n (!f) + readPair L p s % 10

def unusedLabel (p : Cell) (s : Bool) := if s then p.key/100%10 else p.key%10

theorem child_cost {L i : ℕ} {p : Cell} {n s f : Bool}
    (ok : checkChild L i n p s f = true)
    (left : bit (ownLabel i n f) = bit (readPair L p s / 10))
    (right : bit (ownLabel i n (!f)) = bit (readPair L p s % 10)) :
    let req := threshold (L/100) (childKey L i n p s f)
    let sym := symbol (unusedLabel p s)
    checkPayment i n f p (readPair L p s / 10) req (L/100) sym = true ∧
    checkPayment i n (!f) p (readPair L p s % 10) req (L/100) sym = true := by
  simp only [checkChild] at ok
  unfold readPair at left right
  simp only [left,right,bne_self_eq_false,Bool.false_or,Bool.false_eq_true,ite_false,
    Bool.and_eq_true] at ok
  simp only [childKey,readPair,unusedLabel,Bool.and_eq_true]
  exact ⟨ok.1.2,ok.2⟩

end Reservations.Selection
#print axioms Reservations.Selection.linked_payment
#print axioms Reservations.Selection.child_cost
