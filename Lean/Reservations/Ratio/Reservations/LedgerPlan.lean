import Reservations.SlotPlan
import Reservations.RepLedger

/-!
# The undiscounted ledger as a real payment rule

Average the common padding before making any adjustments. The resulting
rule respects the individual bounds and every four-slot test.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1300000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}
  (Z : D.Family) (w : J → Bool → ℝ)

def booked (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  padding (fun i => ((Z j).ledger Z x s i b : ℝ)/(unit:ℝ))/4

def rawPayment (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  if x (D.mark j) ≠ 0 ∧ ¬ 0 ≤ w j b then (3/2:ℝ) else booked Z j b x s

theorem booked_bounds (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    (fundedFloor (D.symbol x s j b) : ℝ)/(unit:ℝ) ≤ booked Z j b x s ∧
      booked Z j b x s ≤ 3/2 := by
  have bound (a : Fin 3) :
      (fundedFloor (D.symbol x s j b) : ℝ) ≤ ((Z j).ledger Z x s a b:ℝ) ∧
      ((Z j).ledger Z x s a b:ℝ) ≤ (Signed.Table.cap:ℝ) := by
    exact_mod_cast (Z j).ledger_bounds Z x s a b
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  unfold booked padding
  norm_num [Signed.Table.cap,unit] at h0 h1 h2 ⊢
  constructor
  · linarith only [(bound 0).1,(bound 1).1,(bound 2).1]
  · linarith only [h0.2,h1.2,h2.2]

theorem payment_ge (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    booked Z j b x s ≤ rawPayment Z w j b x s := by
  unfold rawPayment
  split
  · exact (booked_bounds Z j b x s).2
  · exact le_rfl

theorem floor_fee (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    (fundedFloor (D.symbol x s j b):ℝ)/(unit:ℝ) ≤ rawPayment Z w j b x s :=
  (booked_bounds Z j b x s).1.trans (payment_ge Z w j b x s)

theorem size_raw : D.Size (rawPayment Z w) := by
  have high (j b x s) : rawPayment Z w j b x s ≤ 3/2 := by
    unfold rawPayment
    split
    · exact le_rfl
    · exact (booked_bounds Z j b x s).2
  constructor
  · intro j b x s
    refine ⟨le_trans ?_ (floor_fee Z w j b x s),high _ _ _ _⟩
    have hz : -(Signed.Table.d:ℝ) ≤ (fundedFloor (D.symbol x s j b):ℝ) := by
      exact_mod_cast basic_floor _
    norm_num [Signed.Table.d,unit] at hz ⊢
    linarith
  · intro j b x s h
    refine le_trans ?_ (floor_fee Z w j b x s)
    have hm := (binary (x (D.mark j))).resolve_left h
    by_cases he : x (D.value j b) = 0 <;>
      norm_num [symbol,digit,hm,he,fundedFloor,floorOf,Signed.Table.cap,Signed.Table.d,unit]
  · intro j b x s h e
    apply le_antisymm (high _ _ _ _)
    refine le_trans ?_ (floor_fee Z w j b x s)
    have hm := (binary (x (D.mark j))).resolve_left h
    norm_num [symbol,digit,hm,e,fundedFloor,Signed.Table.cap,unit]

theorem four_booked (hh : D.Distinct) (rest : D.ChildRestriction) : D.FourSlots (booked Z) := by
  intro x s j i k b c act hk eq same
  have h (a : Fin 3) :
      (unit:ℝ) ≤ ((Z j).ledger Z x s a true:ℝ) + ((Z j).ledger Z x s a false:ℝ) +
      ((Z i).ledger Z x s a b:ℝ) + ((Z k).ledger Z x s a c:ℝ) := by
    exact_mod_cast (Z j).rep_pair Z hh rest x s a act hk eq same
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  norm_num [booked,padding,unit] at h₀ h₁ h₂ ⊢
  linarith only [h₀,h₁,h₂]

theorem FourSlots.increase {f g : Payments J A} (h : D.FourSlots f) (up : Pointwise f g) :
    D.FourSlots g := by
  intro x s j i k b c act hk eq same
  exact (h x s j i k b c act hk eq same).trans
    (add_le_add (add_le_add (add_le_add (up _ _ _ _) (up _ _ _ _)) (up _ _ _ _)) (up _ _ _ _))

theorem four_raw_plan (hh : D.Distinct) (rest : D.ChildRestriction) :
    D.FourSlots (rawPayment Z w) :=
  (four_booked Z hh rest).increase (payment_ge Z w)

end Reservations.Selection.System
#print axioms Reservations.Selection.System.size_raw
#print axioms Reservations.Selection.System.four_raw_plan
