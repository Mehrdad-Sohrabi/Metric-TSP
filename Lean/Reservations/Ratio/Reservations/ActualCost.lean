import Reservations.PanelChild

/-!
# Transfer of certified thresholds to an active double panel
-/
noncomputable section
namespace Reservations.Selection.System.Doubled
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 900000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}
    {p : D.Doubled j} {q : D.Profile p.i} {x : Mask A} {s : J → Bool} {e f : Bool}

theorem same_bits {a b : A} (eq : x (a+b) = 0) : decide (x a = 1) = decide (x b = 1) := by
  rw [map_add] at eq
  rw [show x a = x b from add_right_cancel (eq.trans (double_zero _).symm)]

theorem MatchesParent.actual (h : p.MatchesParent q x s e f)
    (act : x (D.mark j) = 0) :
    let z := Profile.double p
    let u := q.addr x s
    let t := q.item x s
    let req := threshold (number z.code / 10 % 10) (z.item x s).key
    let hist := Signed.Table.symbol (unusedLabel t e)
    checkPayment (state u) (rightBit u) f t (D.symbol x s p.k p.b) req
      (number z.code / 10 % 10) hist = true ∧
    checkPayment (state u) (rightBit u) (!f) t (D.symbol x s p.l p.c) req
      (number z.code / 10 % 10) hist = true := by
  intro z u t req hist
  have a : D.symbol x s p.l p.c ≤ 6 := (digit_range _ _ _).2
  have h1 : readPair (number q.code) t e / 10 = D.symbol x s p.k p.b := by
    have he : readPair (number q.code) t e = _ := h.pairs
    omega
  have h2 : readPair (number q.code) t e % 10 = D.symbol x s p.l p.c := by
    have he : readPair (number q.code) t e = _ := h.pairs
    omega
  have hl : ownLabel (state u) (rightBit u) f = D.symbol x s p.i p.d := by
    rw [← h.orientation]; exact q.label _ _ _
  have hr : ownLabel (state u) (rightBit u) (!f) = D.symbol x s p.i (!p.d) := by
    rw [← h.orientation]
    have he : (q.zero ^^ (!f)) = !(q.zero ^^ f) := by cases q.zero <;> cases f <;> rfl
    rw [← he]
    exact q.label _ _ _
  have key : childKey (number q.code) (state u) (rightBit u) t e f = (z.item x s).key := by
    rw [childKey,h1,h2,hl,hr]
    exact (z.transition x s).1.symm
  have eq : number z.code/10%10 = number q.code/100 := p.index.trans q.kind_eq.symm
  unfold req hist
  rw [eq,← key,← h1,← h2]
  apply child_cost h.checked
  · rw [hl,h1]
    simp only [System.symbol,digit_bit]
    exact same_bits (p.left ▸ act)
  · rw [hr,h2]
    simp only [System.symbol,digit_bit]
    exact same_bits (p.right ▸ act)

end Reservations.Selection.System.Doubled
#print axioms Reservations.Selection.System.Doubled.MatchesParent.actual
