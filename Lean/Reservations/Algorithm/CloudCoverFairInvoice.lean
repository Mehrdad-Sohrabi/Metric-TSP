import CloudCoverFairProfiles
import CloudCoverFairDonors
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A fixed support bound on each adjustment suffices for the final
enhanced donor plan. All four possible states are included even when
the actual state is itself determined by the input. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  {k : ℕ} {P : Plan J A} {f : J → Shift J A}

def ShiftBound (D : System I J A) (f : J → Shift J A) (k : ℕ) : Prop :=
  ∀ j b c p, Depends D k (f j b c p)

theorem state_bound (D : System I J A) (j : J) (b : Bool) :
    Depends D 3 (fun x s => (x (D.value j b),x (D.mark j),s j)) := by
  refine (address_bound D j b).determines ?_
  intro x s y t eq
  simp only [address,Prod.mk.injEq] at eq
  have he : s j = t j := by
    have h := eq.2.2
    cases b <;> cases hs : s j <;> cases ht : t j <;> simp_all
  exact Prod.ext eq.1 (Prod.ext eq.2.1 he)

theorem ShiftBound.revised (h : ShiftBound D f k)
    (Z : D.Family) (w : J → Bool → ℝ) (j : J) (b : Bool) :
    Depends D (24+4*k) (revise Z w f j b) := by
  have a := (h j b true true).pair (h j b true false) Prod.mk
  have c := (h j b false true).pair (h j b false false) Prod.mk
  have every := ((reference_bound Z w j b).pair (state_bound D j b) Prod.mk).pair
    (a.pair c Prod.mk) Prod.mk
  refine (every.mono (l:=24+4*k) (by omega)).determines ?_
  intro x s y t eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨hr,hv,hm,hs⟩,⟨h₁,h₂⟩,h₃,h₄⟩ := eq
  simp only [revise,hr,hv,hm,hs]
  cases decide (y (D.value j b) = 0) <;> cases decide (t j = b) <;>
    simp only [h₁,h₂,h₃,h₄]

theorem ShiftBound.invoiced (h : ShiftBound D f k) (hh : D.Distinct)
    (Z : D.Family) (w : J → Bool → ℝ) (u : I → ℝ) :
    ErrorBound D (D.invoice u (revise Z w f)) (24+4*k) := by
  intro j b
  exact (h.revised Z w j b).of_eq (fun _ _ => (D.invoice_slot hh _ _).symm)

theorem ErrorBound.enhanced (h : ErrorBound D P k) (hh : D.Distinct)
    (r : J → Bool → ℝ) : ErrorBound D (D.enhance P r) (k+3) := by
  intro j b
  refine ((h j b).pair (state_bound D j b) Prod.mk).determines ?_
  intro x s y t eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨he,hv,hm,hs⟩ := eq
  simp only [D.enhance_slot hh,spare,Cneg,he,hv,hm,hs]

theorem ShiftBound.enhanced (h : ShiftBound D f k) (hh : D.Distinct)
    (Z : D.Family) (w : J → Bool → ℝ) (u : I → ℝ) (r : J → Bool → ℝ) :
    ErrorBound D (D.enhance (D.invoice u (revise Z w f)) r) (27+4*k) :=
  (show 24+4*k+3 = 27+4*k by omega) ▸ (h.invoiced hh Z w u).enhanced hh r

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.ShiftBound.enhanced
