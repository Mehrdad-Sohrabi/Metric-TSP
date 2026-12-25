import CloudAwardLateCases
import CloudSecondAwardTests
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! High gain with the postponed tests of the concrete selective scan. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {n : ℕ}
    {j t m a : J} {e u v : Bool} {y : A} {f : Price J A}
namespace Late
variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
include H g hb

theorem bounds : Bounds C μ := by
  constructor
  · intro i p b no
    exact ⟨fun c hc => Award.single_test H g hb p hc (fun h => no (h ▸ hc)),
      fun c hc => Award.single_cond H g hb p hc⟩
  · intro i p b hs c hc ne
    exact Award.special_test H g hb p hc ne hs
  intro i m a l u v w b am lm al first other forced
  exact ⟨fun c hc => Award.double_test H g hb am lm al first other hc forced,
    fun c hc => Award.double_cond H g hb am lm al first other hc forced⟩

theorem posted (R : Readable C) (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k))
    (post : ∃ ω, D.hgG (C.δ.tests C.hh ω) q.k q.i q.c ≠ 0)
    {r : ℝ} (rate : r ≤ 20/256 ∨ (r ≤ 21/256 ∧ ¬D.Complementary q) ∨
      ((∀ ω, D.Oriented q (C.δ.tests C.hh ω)) ∧ D.MixedRate q r) ∨
      ((r ≤ 22/256) ∧ ∃ p : D.SinglePair q.k, D.mark p.k + D.mark p.i ∈ C.δ.red q.k q.c)) :
    target C μ q r :=
  posted_of H g hb R (bounds H g hb) q hl hr post rate
end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.posted
