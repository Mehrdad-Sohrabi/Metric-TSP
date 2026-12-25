import Reservations.MatchedCost

/-!
# Equal-sign lower slots in both representations

An absent slot is charged at the cap, which by itself suffices with
three other slots at the floor. For a retained slot in A the stored
left entry is the entry of the retained slot, regardless of orientation.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 850000

def fullValue (i : ℕ) (n r : Bool) (c : Cell) (a b : Fin 3) : Int :=
  if ownLabel i n r = 2 then cap else parentValue i n r c a b

theorem parent_lower {L i : ℕ} {n : Bool} {c : Cell}
    (ok : validCell L i n c = true) (r : Bool) (a b : Fin 3) :
    -d ≤ fullValue i n r c a b := by
  unfold fullValue
  split
  · decide
  by_cases hi : i = 0
  · simp [validCell,hi] at ok
    have he : 4*d ≤ c.left := ok.2.1.1.1
    have ht : -d ≤ c.left := le_trans (by decide : -d ≤ 4*d) he
    simp [parentValue,hi]
    split <;> omega
  · have he : parentValue i n r c a b = debit c n r a b := by
      cases r <;> cases n <;> simp [parentValue,hi,debit,Cell.neg,Cell.pos]
    rw [he]
    exact (debit_bounds (active_check ok hi) a b r).1

namespace System.Doubled
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}
    {p : D.Doubled j} {q : D.Profile p.i} {x : Mask A} {s : J → Bool}

def Paid (p : D.Doubled j) (q : D.Profile p.i) (x : Mask A) (s : J → Bool)
    (u a b : Fin 3) (r : Bool) (k : J) (d : Bool) :=
  let z := Profile.double p
  let t := q.addr x s
  let w := z.addr x s
  let c := z.item x s
  D.preferred x s (D.value p.i (q.zero ^^ r)) = D.preferred x s (D.value k d) →
  unit ≤ Selection.debit c (rightBit w) false u a + Selection.debit c (rightBit w) true u a +
    fullValue (state t) (rightBit t) r (q.item x s) a b + fundedFloor (D.symbol x s k d)

theorem pay_equal (hh : D.Distinct) (act : x (D.mark j) = 0)
    {u a b : Fin 3} {r : Bool} {k : J} {d' : Bool}
    (ok : DoubledCost p q x s u a b r (D.symbol x s k d')) :
    Paid p q x s u a b r k d' := by
  intro same
  let z := Profile.double p
  let t := q.addr x s
  let l := D.symbol x s k d'
  have lo := (debit_bounds (z.active x s act) u a false).1
  have hi := (debit_bounds (z.active x s act) u a true).1
  change -Signed.Table.d ≤ Selection.debit (z.item x s) (rightBit (z.addr x s)) false u a at lo
  change -Signed.Table.d ≤ Selection.debit (z.item x s) (rightBit (z.addr x s)) true u a at hi
  have low : -Signed.Table.d ≤ fullValue (state t) (rightBit t) r (q.item x s) a b :=
    parent_lower (q.transition x s).2.1 r a b
  have low' := basic_floor (D.symbol x s k d')
  change unit ≤ Selection.debit (z.item x s) (rightBit (z.addr x s)) false u a +
    Selection.debit (z.item x s) (rightBit (z.addr x s)) true u a +
    fullValue (state t) (rightBit t) r (q.item x s) a b + fundedFloor (D.symbol x s k d')
  by_cases he : ownLabel (state t) (rightBit t) r = 2
  · rw [fullValue,ite_eq_left he]
    unfold unit Signed.Table.cap
    unfold Signed.Table.d at lo hi low'
    omega
  by_cases hn : D.symbol x s k d' = 2
  · rw [show fundedFloor (D.symbol x s k d') = Signed.Table.cap from ite_eq_left hn]
    unfold unit Signed.Table.cap
    unfold Signed.Table.d at lo hi low
    omega
  have hp : positive (ownLabel (state t) (rightBit t) r) = positive (D.symbol x s k d') := by
    have lab := q.label x s r
    change ownLabel (state t) (rightBit t) r = _ at lab
    rw [lab,symbol_sign hh _ _ _ _ (lab ▸ he),symbol_sign hh _ _ _ _ hn]
    exact same
  rw [fullValue,ite_eq_right he,fundedFloor,ite_eq_right hn]
  apply ok
  change paidPair (ownLabel (state t) (rightBit t) r) _ = true
  simp [paidPair,he,hn,hp]

theorem pay_both (p : D.Doubled j) (q : D.Profile p.i) (hh : D.Distinct)
    (rest : D.ChildRestriction) (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0)
    (pad a b : Fin 3) :
    let u := initialSymbol p q x s pad
    ∃ f, (q.zero ^^ f) = p.d ∧ Paid p q x s u a b f p.k p.b ∧
      Paid p q x s u a b (!f) p.l p.c := by
  obtain ⟨f,eq,h₁,h₂⟩ := p.represented q hh rest x s act pad a b
  exact ⟨f,eq,pay_equal hh act h₁,pay_equal hh act h₂⟩

end System.Doubled
end Reservations.Selection
#print axioms Reservations.Selection.System.Doubled.pay_both
