import CloudAwardSingleMiss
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

open Award

theorem credit_bound (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i)) (R : Readable C)
    (acc : AcceptFacts C μ) (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q) (hu : ¬D.Represented (D.mark q.k))
    (bound : ∀ {u : Option A}, Narrow D u →
      cost μ u (fun z => dry D q.k z ∧ (C.inSpan z (D.mark q.k) ∨
      (∃ S ∈ D.commonTests q.k, ∀ v ∈ S, C.inSpan z v) ∨
      ∃ a ∈ activeOpp C q, C.inSpan z (D.mark q.k + a))) ≤ 3/32 + (activeOpp C q).card/16)
    (b : Bool) : 39/256 ≤ C.gain μ j b := by
  have hc {u : Option A} (hd : Narrow D u) (hv : ValidAt D q.k u) :=
    H.active_credit g hb q hu hd.good hv (bound hd)
  have x := hc (narrow_none D) (by simp [ValidAt])
  have y := hc (narrow_mark D q.i) (valid_mark C.hh (D.ht_ne q.earlier).symm)
  simp only [wt,one_mul] at x
  simp only [wt,mul_assoc (2:ℝ),H.mul] at y
  have net := H.high_canon g R q hl early b
  have due := H.due_bound g hb q hl
  have paid := acc.blocked q.i q.b q.k (D.ht_ne q.earlier)
  have card : (0:ℝ) ≤ (postponed C q).card := Nat.cast_nonneg _
  linarith only [net,due,paid,x,y,card]

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.credit_bound
