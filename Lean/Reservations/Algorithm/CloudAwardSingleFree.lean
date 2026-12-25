import CloudAwardSingleCanon
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k : J} {b d : Bool}
    {a v : A} {m n : ℕ}

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem free_base (g : D.Regular) (R : Readable C) (acc : AcceptFacts C μ) (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q)
    (free : ∀ ω, D.hgG (C.δ.tests C.hh ω) q.k q.i q.c = 0) (b : Bool) :
    (15/128 + μ (fun z => (1 - miss (D.mark q.i) z.x) * ind (C.inSpan z (D.value q.k q.c))))/2 +
    μ (fun z => (1 - miss (D.mark q.k) z.x) * ind (C.inSpan z (D.value q.i q.b))) ≤ C.gain μ j b := by
  have zero (z : Outcome J A) : dueOpp C q z = 0 := by
    unfold dueOpp hgC
    rw [Finset.card_eq_zero.mp (free z.ω),Finset.sum_empty]
  have t := H.high_canon g R q hl early b
  simp only [zero,mul_zero,zero_mul,H.unit] at t
  linarith only [t,H.high_paid R q,H.high_conditional R q,acc.accepted q.k q.c]

theorem free_gain (g : D.Regular) (R : Readable C) (acc : AcceptFacts C μ) (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q)
    (free : ∀ ω, D.hgG (C.δ.tests C.hh ω) q.k q.i q.c = 0) (b : Bool) :
    21/256 + μ (fun z => (1 - miss (D.mark q.k) z.x) * ind (C.inSpan z (D.value q.i q.b))) ≤
      C.gain μ j b := by
  have ne : q.i ≠ q.k := fun eq => q.earlier.ne (congrArg D.ht eq)
  linarith only [H.free_base g R acc q hl early free b,acc.blocked q.k q.c q.i ne]

theorem free_plus (g : D.Regular) (R : Readable C) (acc : AcceptFacts C μ) (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q)
    (free : ∀ ω, D.hgG (C.δ.tests C.hh ω) q.k q.i q.c = 0) (b : Bool)
    (sharp : 7/128 ≤ μ (fun z => (1 - miss (D.mark q.i) z.x) * ind (C.inSpan z (D.value q.k q.c)))) :
    22/256 + μ (fun z => (1 - miss (D.mark q.k) z.x) * ind (C.inSpan z (D.value q.i q.b))) ≤
      C.gain μ j b := by
  linarith only [H.free_base g R acc q hl early free b,sharp]

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.free_gain
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.free_plus
