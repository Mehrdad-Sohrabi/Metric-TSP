import Reservations.PaperResidual
import Reservations.SettlementSize

/-!
# Active short-row tests for §13

The coefficient vector only changes payments at inactive marks. Every
such change increases the payment from its zero-vector value. We can
therefore use one vector for all short rows, and the ledger handles the
inactive individual bounds. Four-slot rows only need to be checked when
the total decreased from the booked ledger.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 850000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    (Z : D.Family) (f : J → Shift J A)

def PanelCuts : Prop :=
  ∀ w : J → Bool → ℝ, let y := revise Z w f
    D.Size y ∧ D.FourMixed y ∧ D.FourSlots y ∧ D.FiveSlots y

theorem active_revise (w : J → Bool → ℝ) {j : J} {x : Mask A}
    (h : x (D.mark j) = 0) (b : Bool) (s : J → Bool) :
    revise Z w f j b x s = revise Z 0 f j b x s := by
  have a := physical_fee Z w x s j b
  have c := physical_fee Z 0 x s j b
  simp only [rawPayment,h,ne_eq,not_true_eq_false,false_and,ite_false] at a c
  exact congrArg (· + _) (add_right_cancel (a.symm.trans c))

theorem inactive_revise (w : J → Bool → ℝ) {j : J} {x : Mask A}
    (h : x (D.mark j) ≠ 0) (b : Bool) (s : J → Bool) :
    revise Z w f j b x s = rawPayment Z w j b x s := by
  rw [physical_fee]
  simp [revise,discount,h]

theorem revise_mono (w : J → Bool → ℝ) :
    Pointwise (revise Z 0 f) (revise Z w f) := by
  intro j b x s
  by_cases h : x (D.mark j) = 0
  · exact (active_revise Z f w h b s).symm.le
  rw [inactive_revise Z f 0 h,inactive_revise Z f w h]
  simpa [rawPayment] using payment_ge Z w j b x s

theorem panelCuts_iff :
    PanelCuts Z f ↔
      (∀ j b (x : Mask A) s, x (D.mark j) = 0 → within (revise Z 0 f j b x s)) ∧
      D.FourMixed (revise Z 0 f) ∧ D.FourSlots (revise Z 0 f) ∧ D.FiveSlots (revise Z 0 f) := by
  constructor
  · intro h
    exact ⟨fun j b x s _ => (h 0).1.range j b x s,(h 0).2⟩
  rintro ⟨range,mix,four,five⟩ w
  have mono := revise_mono Z f w
  refine ⟨⟨?_,?_,?_⟩,?_,four.increase mono,?_⟩
  · intro j b x s
    by_cases h : x (D.mark j) = 0
    · rw [active_revise Z f w h]
      exact range _ _ _ _ h
    rw [inactive_revise Z f w h]
    exact (size_raw Z w).range _ _ _ _
  · intro j b x s h
    rw [inactive_revise Z f w h]
    exact (size_raw Z w).retained _ _ _ _ h
  · intro j b x s h he
    rw [inactive_revise Z f w h]
    exact (size_raw Z w).absent _ _ _ _ h he
  · intro x s j i b a act ha ns eq hi hx hb
    rw [active_revise Z f w act,active_revise Z f w act,active_revise Z f w hi]
    exact mix x s j i b a act ha ns eq hi hx hb
  · intro x s j i k l b c e act ab ac bc eq hi hk hl he
    rw [active_revise Z f w act,active_revise Z f w act,active_revise Z f w hi,
      active_revise Z f w hk,active_revise Z f w hl]
    exact five x s j i k l b c e act ab ac bc eq hi hk hl he

end Reservations.Selection.System
#print axioms Reservations.Selection.System.panelCuts_iff
