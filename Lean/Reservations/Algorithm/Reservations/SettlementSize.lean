import Reservations.IncBounds

/-!
# The final slots respect every individual bound
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j : J} {p : D.Profile j}

theorem ZeroSources.bounded (a : ZeroSources p) (reg : D.Regular) (hh : D.Distinct)
    (b C pos : Bool) (x : Mask A) (s : J → Bool)
    {m y : ℝ} (test : Exceptions (number p.code) C (p.item x s).key m y)
    (hm : within m) (hy : within y) :
    within ((if pos then y else m) + a.shift b C pos x s) := by
  cases pos
  · have h := a.pointwise reg hh b C x s
    have h₀ := a.range x s
    have hp := test.small (.inl a.layout)
    unfold within at *
    simp only [shift,Bool.false_eq_true,ite_false]
    constructor <;> linarith
  · simpa [shift] using hy

theorem Settlement.bounded (a : Settlement p) (reg : D.Regular) (hh : D.Distinct)
    (b C pos : Bool) (x : Mask A) (s : J → Bool)
    {m y : ℝ} (test : number p.code < 330 → Exceptions (number p.code) C (p.item x s).key m y)
    (hm : within m) (hy : within y) :
    within ((if pos then y else m) + a.inc b C pos x s) := by
  cases a with
  | zero t => exact t.bounded reg hh _ _ _ _ _ (test (by rw [t.layout]; decide)) hm hy
  | single t => exact t.bounded reg hh _ _ _ _ _ (test (by rw [t.layout]; decide)) hm hy
  | child t =>
    have lo : number p.code < 330 := by have he := t.layout; omega
    exact t.bounded _ _ _ _ _ (test lo) hm hy
  | plain hi hg => simp only [inc,add_zero]; split <;> assumption

theorem settlement_size (Z : D.Family) (v : Statements Z) (reg : D.Regular) (hh : D.Distinct)
    (w : J → Bool → ℝ) : D.Size (settled Z v w) := by
  have base := size_raw Z w
  constructor
  · intro j b x s
    by_cases he : x (D.mark j) = 0
    · rw [active_settled Z v w j b s he]
      have hb := (v j).bounded reg hh b (decide (x (D.value j b) = 0)) (decide (s j = b)) x s
        (raw_rules Z w j b s he) (base.range j (!s j) x s) (base.range j (s j) x s)
      have eq : (if decide (s j = b) then rawPayment Z w j (s j) x s
           else rawPayment Z w j (!s j) x s) = rawPayment Z w j b x s := by
        cases s j <;> cases b <;> rfl
      rw [eq] at hb
      exact hb
    · rw [inactive_settled _ _ _ _ _ _ he]
      exact base.range _ _ _ _
  · intro j b x s hm
    rw [inactive_settled _ _ _ _ _ _ hm]
    exact base.retained _ _ _ _ hm
  · intro j b x s hm he
    rw [inactive_settled _ _ _ _ _ _ hm]
    exact base.absent _ _ _ _ hm he

end Reservations.Selection.System
#print axioms Reservations.Selection.System.settlement_size
