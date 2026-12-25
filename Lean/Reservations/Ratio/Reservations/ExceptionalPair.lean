import Reservations.PairCredit

/-!
# Local tests for reimbursement from eligible slots

A four-slot circuit with no change at its owner and no reduced parent
slot is automatic. In a single representation only the two source
panels need a test. In a double the test concerns a decrease of the
child's sum or of a parent entry.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1300000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] (Z : D.Family) (v : Statements Z)

def firm (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  settled Z v 0 j b x s

theorem firm_le (w : J → Bool → ℝ) : Pointwise (firm Z v) (settled Z v w) := by
  intro j b x s
  by_cases h : x (D.mark j) = 0
  · rw [firm,active_settled _ _ _ _ _ _ h,active_settled _ _ _ _ _ _ h]
    simp [rawPayment,h]
  · rw [firm,inactive_settled _ _ _ _ _ _ h,inactive_settled _ _ _ _ _ _ h]
    simpa [rawPayment] using payment_ge Z w j b x s

def surplus (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  firm Z v j b x s - D.floorCharge j b x s

def spread (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  firm Z v j b x s - booked Z j b x s

theorem actual_change {j : J} {x : Mask A} {s : J → Bool} (act : x (D.mark j) = 0) :
    firm Z v j true x s + firm Z v j false x s =
      booked Z j true x s + booked Z j false x s + (v j).payment x s := by
  simp only [firm,active_settled Z v _ j _ s act,rawPayment,act,ne_eq,not_true_eq_false,
     false_and,ite_false,Settlement.payment]
  ring

def PairSupport : Prop :=
  ∀ (x : Mask A) (s : J → Bool) j i k b c,
  x (D.mark j) = 0 → D.ht k < D.ht i →
  D.mark j = D.value i b+D.value k c →
  D.preferred x s (D.value i b) = D.preferred x s (D.value k c) →
  if D.Double j then
    ((v j).payment x s < 0 ∨ spread Z v i b x s < 0) →
    0 ≤ (v j).payment x s + spread Z v i b x s + surplus Z v k c x s
  else
    0 < (v j).claim x s → (v j).claim x s ≤ surplus Z v i b x s + surplus Z v k c x s

theorem pair_supported (reg : D.Regular) (hh : D.Distinct) (rest : D.ChildRestriction)
    (h : PairSupport Z v) : D.FourSlots (firm Z v) := by
  intro x s j i k b c act hk eq same
  have hbase := floor_raw Z hh rest act hk eq same
  have source := h x s j i k b c act hk eq same
  have first := settled_floor Z v reg hh 0 i b x s
  have second := settled_floor Z v reg hh 0 k c x s
  change D.floorCharge _ _ _ _ ≤ firm Z v _ _ _ _ at first second
  rw [actual_change Z v act]
  by_cases hd : D.Double j
  · rw [ite_eq_left hd] at source hbase
    by_cases he : (v j).payment x s < 0 ∨ spread Z v i b x s < 0
    · have hp := source he
      unfold spread surplus at hp
      linarith only [hp,hbase]
    · push Not at he
      unfold spread at he
      linarith only [hbase,he.1,he.2,second]
  · rw [ite_eq_right hd] at source hbase
    have relief := (v j).relief reg hh x s act
    by_cases he : 0 < (v j).claim x s
    · have hp := source he
      unfold surplus at hp
      linarith only [hp,hbase,relief]
    · linarith only [he,hbase,relief,first,second]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.pair_supported
