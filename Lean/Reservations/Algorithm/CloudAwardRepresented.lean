import CloudAwardLossCounts
import CloudAwardRates
import CloudAwardCatLow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # All rates for represented marks, from local probabilities and the high cases -/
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

namespace FairLaw
variable (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i,D.Below D.n (D.raw i)) (R : Readable C) (acc : AcceptFacts C μ)
    (zero : ZeroFacts C μ) (cat : CatFacts C μ)
    (L : (C.δ.scan C.hh).Allocation)
    (cnt : (C.δ.scan C.hh).SlotCounts L.Z L.gains.numbers)
include H g hb R acc zero cnt

theorem represented_loss (j : J) (hr : D.Represented (D.mark j)) :
    C.collapse μ j ≤ lossCap L j := by
  cases hz : L.Z j with
  | empty no => exact (no hr).elim
  | double h =>
    rw [(double_rates L h hz).1,H.double_zero_loss h]
  | single q =>
    rw [single_loss_rate L q hz]
    split
    · exact H.single_bound g hb R q
    next h => exact H.loss_count g hb R acc zero q (cnt.loss j q hz h)

include cat

theorem represented_of_high
    (high : ∀ j (q : D.SinglePair j), L.Z j = .single q →
      D.height (D.mark q.k) < D.ht q.i → (C.δ.scan C.hh).EarlyTests q → ∀ b,
      33/256 + SelectiveScan.extra D L.gains.numbers j/(4*16384*(Signed.T:ℝ)) ≤ C.gain μ j b) :
    RepresentedFacts C μ L := by
  refine ⟨H.represented_loss g hb R acc zero L cnt,?_⟩
  intro j b hr
  cases hz : L.Z j with
  | empty no => exact (no hr).elim
  | double h =>
    rw [(double_rates L h hz).2]
    exact H.double_gain g R acc h b
  | single q =>
    apply (single_gain_rate L q hz).trans
    rcases le_or_gt (D.ht q.i) (D.height (D.mark q.k)) with low|lt
    · exact H.all_low g R acc cat q low (cnt.low j q hz low) b
    exact high j q hz lt (C.δ.early C.hh g q lt) b

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.represented_of_high
