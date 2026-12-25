import CloudAwardSingleFree
import CloudAwardLateNet
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! From posted prices to a uniform lower bound for a represented upper mark. -/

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


open SelectiveScan
variable {Z : D.Family} {N : J → Totals}


def PostedPrices (C : Source D) (μ : Mean J A) (q : D.SinglePair j) :=
  (∃ ω, D.hgG (C.δ.tests C.hh ω) q.k q.i q.c ≠ 0) → ∀ {r : ℝ},
    (r ≤ 20/256 ∨
      (r ≤ 21/256 ∧ ¬D.Complementary q) ∨
      ((∀ ω, D.Oriented q (C.δ.tests C.hh ω)) ∧ D.MixedRate q r) ∨
      (r ≤ 22/256 ∧ ∃ p : D.SinglePair q.k, D.mark p.k + D.mark p.i ∈ C.δ.red q.k q.c)) →
    Late.target C μ q r

theorem price21 {q : D.SinglePair j} (late : PostedPrices C μ q)
    (post : ∃ ω, D.hgG (C.δ.tests C.hh ω) q.k q.i q.c ≠ 0) :
    Late.target C μ q (21/256) := by
  apply late post
  by_cases comp : D.Complementary q
  · exact Or.inr (Or.inr (Or.inl ⟨fun ω => D.complementary_oriented C.hh q comp _,Or.inl le_rfl⟩))
  exact Or.inr (Or.inl ⟨le_rfl,comp⟩)

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem uniform21 (g : D.Regular) (R : Readable C) (acc : AcceptFacts C μ) (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q) (late : PostedPrices C μ q) :
    Late.target C μ q (21/256) := by
  by_cases post : ∃ ω, D.hgG (C.δ.tests C.hh ω) q.k q.i q.c ≠ 0
  · exact price21 late post
  push Not at post
  exact H.free_gain g R acc q hl early post

theorem high_lower (g : D.Regular) (R : Readable C) (acc : AcceptFacts C μ) (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q) (counts : (C.δ.scan C.hh).SlotCounts Z N)
    (hz : Z j = .single q) (hr : D.Represented (D.mark q.k)) (hu : ¬D.Represented (D.mark q.i))
    (late : PostedPrices C μ q) (b : Bool) :
    33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ C.gain μ j b := by
  apply count_shiftP (counts.categoryOne j q hz hl hr hu) (g₀:=39/256) (by norm_num [Signed.T])
  linarith only [H.uniform21 g R acc q hl early late b,
    acc.blocked_unrep q.i q.b q.k (D.ht_ne q.earlier) hu]

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.high_lower
