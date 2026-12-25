import Reservations.ChildLedger
import Reservations.SinglePayment

/-!
# Reading the proper child transition at a parent

A parent with a single representation selects its only pair. A parent
with two representations uses the assigned pair and passes the unused
slot to the history. All calculations here are pointwise.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1000000

theorem label_read : ∀ (a h : F) (s r : Bool),
    ownLabel (state (a,h,s)) (rightBit (a,h,s)) r =
    digit (if r then a+h else a) h (s ^^ r) := by decide

theorem label_history : ∀ (a h : F) (s : Bool),
    Signed.Table.symbol (digit a h s) = (history h s).val := by decide

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}

def Profile.addr (p : D.Profile j) (x : Mask A) (s : J → Bool) :=
  (encode (p.read x s)).1
def Profile.item (p : D.Profile j) (x : Mask A) (s : J → Bool) :=
  retrieve p.code (p.read x s)

theorem Profile.addr_val (p : D.Profile j) (x : Mask A) (s : J → Bool) :
    p.addr x s = (x (D.value j p.zero),x (D.mark j),decide (s j = p.zero)) := by
  cases p <;> rfl

theorem Profile.label (p : D.Profile j) (x : Mask A) (s : J → Bool) (r : Bool) :
    ownLabel (state (p.addr x s)) (rightBit (p.addr x s)) r =
    D.symbol x s j (p.zero ^^ r) := by
  rw [p.addr_val,label_read]
  cases r
  · simp [symbol]
  · have he : D.value j (!p.zero) = D.value j p.zero + D.mark j := by
      rw [← D.partner j p.zero,← add_assoc,double_zero,zero_add]
    have hs : (!decide (s j = p.zero)) = decide (s j = !p.zero) := by
      cases s j <;> cases p.zero <;> rfl
    simp [symbol,he,hs]

theorem Profile.item_ok (p : D.Profile j) (x : Mask A) (s : J → Bool)
    (hn : number p.code ≠ 0) :
    checkTransition (number p.code) (state (p.addr x s)) (rightBit (p.addr x s)) (p.item x s) =
      true := (p.transition x s).2.2.resolve_left hn

theorem Doubled.bounds (p : D.Doubled j) :
    300 ≤ number (Profile.double p).code ∧ number (Profile.double p).code < 340 ∧
    number (Profile.double p).code / 100 = 3 ∧
    (number (Profile.double p).code%10 == 1) = p.flag := by
  simp only [Profile.code,doubleCode]
  cases p.flag <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> decide

theorem Profile.kind_eq (p : D.Profile j) : number p.code / 100 = D.kind j := by
  cases p with
  | empty no =>
    have ne : ¬ D.Double j := fun h => no (D.double_repr j h)
    have hp : ¬ D.pairedChild j := by
      rintro ⟨i,k,b,c,lt,he,_⟩
      exact no ⟨i,k,b,c,lt,he⟩
    simp [kind,hp,ne,no,code,number]
  | single h =>
    have yes : D.Represented (D.mark j) :=
      ⟨_,_,_,_,h.earlier,h.pair.trans (add_comm _ _)⟩
    simp only [code,kind,h.single,ite_false,yes,ite_true]
    split <;> decide
  | double h =>
    rw [h.bounds.2.2.1]
    simp [kind,h.double]

theorem Doubled.index (p : D.Doubled j) :
    number (Profile.double p).code / 10 % 10 = D.kind p.i := by
  have h := D.positive_kind p.i p.parent_repr
  simp only [Profile.code,doubleCode]
  rcases h with h|h|h <;> rw [h] <;> cases p.flag <;> decide

structure Doubled.MatchesParent (p : D.Doubled j) (q : D.Profile p.i)
    (x : Mask A) (s : J → Bool) (e f : Bool) : Prop where
  orientation : (q.zero ^^ f) = p.d
  pairs : readPair (number q.code) (q.item x s) e =
    10*D.symbol x s p.k p.b + D.symbol x s p.l p.c
  checked : checkChild (number q.code) (state (q.addr x s)) (rightBit (q.addr x s))
    (q.item x s) e f = true

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.Profile.label
