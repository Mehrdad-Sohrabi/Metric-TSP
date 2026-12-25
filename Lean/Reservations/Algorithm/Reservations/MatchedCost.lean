import Reservations.ActualCost
import Reservations.LinkPanel

/-!
# Both four-slot tests for a genuine double panel

Each of the two representations receives the same verified own sum.
For a parent of kind three the history used by this sum consists of the
unused symbol and the first parent symbol. For a parent of kind one or
two the child sum is independent of the history.
-/
noncomputable section
namespace Reservations.Selection.System.Doubled
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 950000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}
    {p : D.Doubled j} {q : D.Profile p.i} {x : Mask A} {s : J → Bool} {e f : Bool}

theorem parent_empty (q : D.Profile j) (x : Mask A) (s : J → Bool)
    (ne : D.kind j ≠ 3) : (q.item x s).history = [] := by
  have hi : number q.code < 330 := by
    cases q with
    | empty _ => simp [Profile.code,number]
    | single h => simp only [Profile.code]; split <;> decide
    | double h => exact (ne (by simp [kind,h.double])).elim
  have ok := (q.transition x s).2.1
  simp only [validCell,Bool.and_eq_true] at ok
  have hh := ok.2
  split at hh
  · rw [Bool.and_eq_true] at hh
    exact List.isEmpty_iff.mp hh.2
  simp only [validActive,Bool.and_eq_true] at hh
  have h := hh.1.1.1.1.1.2
  rw [ite_eq_right (by omega)] at h
  exact List.isEmpty_iff.mp h

def DoubledCost (p : D.Doubled j) (q : D.Profile p.i) (x : Mask A) (s : J → Bool)
    (u a b : Fin 3) (r : Bool) (l : ℕ) :=
  let z := Profile.double p
  let t := q.addr x s
  let w := z.addr x s
  let c := z.item x s
  paidPair (ownLabel (state t) (rightBit t) r) l = true →
  unit ≤ Selection.debit c (rightBit w) false u a + Selection.debit c (rightBit w) true u a +
    parentValue (state t) (rightBit t) r (q.item x s) a b + floorOf l

theorem MatchesParent.both (h : p.MatchesParent q x s e f)
    (act : x (D.mark j) = 0) (u a b : Fin 3)
    (align : D.kind p.i = 3 →
      Signed.Table.symbol (unusedLabel (q.item x s) e) = u.val) :
    DoubledCost p q x s u a b f (D.symbol x s p.k p.b) ∧
    DoubledCost p q x s u a b (!f) (D.symbol x s p.l p.c) := by
  let z := Profile.double p
  have hn : state (z.addr x s) ≠ 0 := by
    rw [Profile.addr_val]
    simp [state,act]
    split <;> decide
  have lo : 300 ≤ number z.code := p.bounds.1
  have hi : number z.code < 340 := p.bounds.2.1
  have empty : number z.code/10%10 ≠ 3 → (q.item x s).history = [] :=
    fun n => parent_empty q x s (fun eq => n (p.index.trans eq))
  have test := z.item_ok x s (by omega)
  simp only [checkTransition,Bool.and_eq_true] at test
  have t := h.actual act
  dsimp only at t
  have repl (y : Bool) (l : ℕ)
      (pay : checkPayment (state (q.addr x s)) (rightBit (q.addr x s)) y (q.item x s) l
       (threshold (number z.code/10%10) (z.item x s).key) (number z.code/10%10)
       (Signed.Table.symbol (unusedLabel (q.item x s) e)) = true) :
      DoubledCost p q x s u a b y l := by
    intro active
    apply linked_payment lo hi hn test.1.1 empty u a b _ active
    by_cases hm : D.kind p.i = 3
    · rw [align hm] at pay
      exact pay
    · have hne : number z.code/10%10 ≠ 3 := fun eq => hm (p.index.symm.trans eq)
      simpa [checkPayment,hne] using pay
  exact ⟨repl _ _ t.1,repl _ _ t.2⟩

def initialSymbol (p : D.Doubled j) (q : D.Profile p.i) (x : Mask A) (s : J → Bool)
    (pad : Fin 3) :=
  match q with
  | .double h => p.symbol h x s
  | _ => pad

theorem represented (p : D.Doubled j) (q : D.Profile p.i) (hh : D.Distinct)
    (rest : D.ChildRestriction) (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0)
    (pad a b : Fin 3) :
    let u := initialSymbol p q x s pad
    ∃ f, (q.zero ^^ f) = p.d ∧
      DoubledCost p q x s u a b f (D.symbol x s p.k p.b) ∧
      DoubledCost p q x s u a b (!f) (D.symbol x s p.l p.c) := by
  cases q with
  | empty h => exact (h p.parent_repr).elim
  | single t =>
    obtain ⟨f,h⟩ := p.matches_single t hh x s
    refine ⟨f,h.orientation,h.both act pad a b ?_⟩
    intro he
    have eq := (Profile.single t).kind_eq
    rw [he] at eq
    simp only [Profile.code] at eq
    split at eq <;> contradiction
  | double t =>
    obtain ⟨e,f,h,eq⟩ := p.matches_double t hh rest x s
    exact ⟨f,h.orientation,h.both act _ a b (fun _ => eq)⟩

end Reservations.Selection.System.Doubled
#print axioms Reservations.Selection.System.Doubled.MatchesParent.both

#print axioms Reservations.Selection.System.Doubled.represented
