import CloudAwardFresh
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Local facts used by the represented-gain comparison -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k : J} {b d : Bool}
    {a v : A} {m n : ℕ}

structure Readable (C : Source D) : Prop where
  pin : ∀ j {v : A}, D.Top (D.ht j) v → Short D 64 v →
    Knows C (D.ht j) 256 (fun z => ind (C.inSpan z v))

structure AcceptFacts (C : Source D) (μ : Mean J A) : Prop where
  accepted : ∀ j b, 15/128 ≤ C.picked μ j b
  unrep : ∀ j b, ¬ D.Represented (D.mark j) → 9/64 ≤ C.picked μ j b
  blocked : ∀ j b k, k ≠ j → 3/64 ≤
    μ (fun z => (1 - miss (D.mark k) z.x) * ind (C.inSpan z (D.value j b)))
  blocked_unrep : ∀ j b k, k ≠ j → ¬ D.Represented (D.mark j) → 9/128 ≤
    μ (fun z => (1 - miss (D.mark k) z.x) * ind (C.inSpan z (D.value j b)))

theorem Readable.slot (R : Readable C) (j : J) (b : Bool) :
    Knows C (D.ht j) 256 (fun z => ind (C.inSpan z (D.value j b))) :=
  R.pin j (D.top _ _) ((Short.value _ _ _).mono (by decide))

theorem FairLaw.pick_pair (H : FairLaw C μ) (R : Readable C) (j : J) (b : Bool) :
    2 * C.picked μ j b =
      μ (fun z => ind (D.AllowedAt (C.rule z) z.x z.s j b)) := by
  refine (H.pair_coin (R.slot j b) (by decide)).trans ?_
  exact congrArg μ (funext (fun z => D.slot_pairedR (C.rule z) z.x z.s j b))

theorem FairLaw.exclusion (H : FairLaw C μ) (g : D.Regular) (R : Readable C) (j : J) (b : Bool) :
    2 * C.picked μ j b = 1/2 -
      μ (fun z => miss (D.mark j) z.x * ind (D.ExclAt (C.rule z) z.x z.s j b)) := by
  rw [H.pick_pair R]
  simp only [D.ind_allowedAt,H.sub,H.fresh_mark g]

end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.exclusion
