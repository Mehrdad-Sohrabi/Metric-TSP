import Reservations.Interpolate

/-!
# Preliminary adjustments indexed by owner, side, state and designation
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1200000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
  {j : J}

abbrev Shift (J A : Type) [AddCommGroup A] [Module F A] :=
  Bool → Bool → Bool → Draw J A

def revise (Z : D.Family) (w : J → Bool → ℝ) (f : J → Shift J A) : Payments J A :=
  fun j b x s => reference Z w j b x s +
    (if x (D.mark j) = 0 then f j b (decide (x (D.value j b) = 0)) (decide (s j = b)) x s else 0)

def statistic (D : System I J A) (j : J) (f : Shift J A) (b C pos : Bool) : ℝ :=
  D.stageMean j b C pos (f b C pos)

def totalShift (D : System I J A) (j : J) (f : Shift J A) (b : Bool) :=
  D.statistic j f b false false + D.statistic j f b false true +
  D.statistic j f b true false + D.statistic j f b true true

def creditShift (D : System I J A) (j : J) (f : Shift J A) (b : Bool) :=
  D.statistic j f b true false - D.statistic j f b true true

structure Limits (p : D.Profile j) (f : Shift J A) (e k : ℝ) : Prop where
  allow : D.Allowance j p.rates e k
  neg : ∀ b, D.statistic j f b true false ≤ (holdback (number p.code):ℝ)
  sum : D.totalShift j f true + D.totalShift j f false ≤ 4*((p.rates.charge:ℝ)+e)
  low : ∀ b, (p.rates.charge:ℝ)+(p.rates.extra:ℝ)+k ≤ D.creditShift j f b
  high : ∀ b, D.creditShift j f b ≤
    (p.rates.charge:ℝ)+(p.rates.extra:ℝ)+(p.rates.debit:ℝ)

theorem revised_statistic (Z : D.Family) (w : J → Bool → ℝ) (f : J → Shift J A)
    (j : J) (b C pos : Bool) :
    D.stageMean j b C pos (increments Z w (revise Z w f) j b) =
      D.statistic j (f j) b C pos := by
  apply D.stage_congr
  intro x s hm hv hb
  simp [increments,revise,hm,hv,hb]

theorem Limits.changes {Z : D.Family} {f : J → Shift J A} {e k : ℝ}
    (h : Limits (Z j) (f j) e k) (w : J → Bool → ℝ) :
    Changes Z w (revise Z w f) j e k := by
  have he := revised_statistic Z w f j
  refine ⟨h.allow,?_,?_,?_,?_,?_⟩
  · intro b x s hn
    simp [increments,revise,hn]
  · intro b
    rw [he]
    exact h.neg b
  · simp only [csum,he]
    exact h.sum
  · simp only [deltaC,he]
    exact h.low
  · simp only [deltaC,he]
    exact h.high

def ShiftTarget (D : System I J A) : Prop :=
  ∃ (Z : D.Family) (f : J → Shift J A), (∀ j, ∃ e k, Limits (Z j) (f j) e k) ∧
  ∀ w : J → Bool → ℝ, let g := revise Z w f
  D.Size g ∧ D.FourMixed g ∧ D.FourSlots g ∧ D.FiveSlots g

theorem ShiftTarget.changes (h : D.ShiftTarget) : D.ChangesTarget := by
  obtain ⟨Z,f,lim,ok⟩ := h
  intro w
  obtain ⟨hf,hm,h₄,h₅⟩ := ok w
  refine ⟨Z,_,hf,hm,h₄,h₅,fun j => ?_⟩
  obtain ⟨e,k,h⟩ := lim j
  exact ⟨e,k,h.changes w⟩

theorem first_of_shifts [Fintype I] (hh : D.Distinct) (g : D.Regular)
    (h : D.ShiftTarget) : D.FirstTarget := first_of_changes hh g h.changes

end Reservations.Selection.System
#print axioms Reservations.Selection.System.first_of_shifts
