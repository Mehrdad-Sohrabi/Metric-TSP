import Reservations.RateCapacity

/-!
# Conditional changes suffice for the full signed inequality

The threshold on the B+C sum is shared by the two slots. For state C,
each slot has its own lower and upper bounds on the change in its
negative-minus-positive difference. All units here are actual errors.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1200000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
  (Z : D.Family) (w : J → Bool → ℝ) (f : Payments J A)

def increments (j : J) (b : Bool) : Draw J A :=
  fun x s => f j b x s - reference Z w j b x s

def deltaC (j : J) (b : Bool) :=
  D.stageMean j b true false (increments Z w f j b) -
    D.stageMean j b true true (increments Z w f j b)

structure Changes (j : J) (e k : ℝ) : Prop where
  allowance : D.Allowance j (Z j).rates e k
  inactive : ∀ b (x : Mask A) s, x (D.mark j) ≠ 0 → increments Z w f j b x s = 0
  negativeMean : ∀ b, D.stageMean j b true false (increments Z w f j b) ≤
    (holdback (number (Z j).code):ℝ)
  own : D.csum j true (increments Z w f j true)+D.csum j false (increments Z w f j false) ≤
    4*(((Z j).rates.charge:ℝ)+e)
  low : ∀ b, ((Z j).rates.charge:ℝ)+((Z j).rates.extra:ℝ)+k ≤ deltaC Z w f j b
  high : ∀ b, deltaC Z w f j b ≤
    ((Z j).rates.charge:ℝ)+((Z j).rates.extra:ℝ)+((Z j).rates.debit:ℝ)

variable {Z w f} {j : J} {e k : ℝ}

theorem Changes.rebate (h : Changes Z w f j e k) (g : D.Regular) (hh : D.Distinct) :
    D.Rebate Z w f j e k := by
  have hc (b) : D.adjustment Z w f j b = deltaC Z w f j b := by
    have h₁ := D.stage_credit j b (increments Z w f) (h.inactive b)
    unfold deltaC
    rw [← h₁]
    simp only [adjustment,singleMean,increments,mul_sub,D.mean_sub]
    ring
  refine ⟨h.allowance,fun b => room_from_increment Z w j b g hh f (h.negativeMean b),?_,
    fun b _ => (h.low b).trans_eq (hc b).symm,fun b _ => (hc b).le.trans (h.high b)⟩
  have he : D.jointMean (increments Z w f) j =
      D.jointMean f j-D.jointMean (reference Z w) j := by
    simp only [jointMean,increments,mul_add,mul_sub,D.mean_add,D.mean_sub]
    ring
  rw [← he,D.stage_joint]
  linarith only [h.own]

def ChangesTarget (D : System I J A) : Prop :=
  ∀ w : J → Bool → ℝ, ∃ (Z : D.Family) (f : Payments J A),
    D.Size f ∧ D.FourMixed f ∧ D.FourSlots f ∧ D.FiveSlots f ∧
    ∀ j, ∃ e k, Changes Z w f j e k

theorem rebates_of_changes (hh : D.Distinct) (g : D.Regular)
    (h : D.ChangesTarget) : D.RebateTarget := by
  intro w
  obtain ⟨Z,f,hf,hm,h₄,h₅,t⟩ := h w
  refine ⟨Z,f,hf,hm,h₄,h₅,?_⟩
  intro j
  obtain ⟨e,k,h⟩ := t j
  exact ⟨_,_,h.rebate g hh⟩

theorem first_of_changes [Fintype I] (hh : D.Distinct) (g : D.Regular)
    (h : D.ChangesTarget) : D.FirstTarget :=
  D.first_of_rebates hh g (rebates_of_changes hh g h)

end Reservations.Selection.System
#print axioms Reservations.Selection.System.first_of_changes
