import CloudAwardSingleSlot
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! High complementary and noncomplementary pairs, by the two slot budgets. -/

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


namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem paired_credit (g : D.Regular) (R : Readable C) (acc : AcceptFacts C μ)
    (B : SlotBounds C μ) (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q) (counts : (C.δ.scan C.hh).SlotCounts Z N)
    (hz : Z j = .single q) (hr : D.Represented (D.mark q.k))
    (lower : D.Represented (D.mark q.i)) (late : PostedPrices C μ q) (b : Bool) :
    33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ C.gain μ j b := by
  have base := H.uniform21 g R acc q hl early late b
  rcases le_or_gt (extra D N j) 0 with zero|pos
  · apply count_shiftP zero (g₀:=33/256) (by norm_num)
    linarith only [base,acc.blocked q.i q.b q.k (D.ht_ne q.earlier)]
  obtain ⟨slot,low,ex⟩ := counts.high j q hz hl hr lower pos
  have sharp := B.conditional g (D.ht_ne q.earlier).symm lower hr (by rw [add_comm]; exact slot) low
  rcases ex with small|⟨large,upper,orient⟩
  · apply count_shiftP small (g₀:=35/256) (by norm_num [Signed.T])
    linarith only [base,sharp]
  apply count_shiftP large (g₀:=36/256) (by norm_num [Signed.T])
  linarith only [H.uniform22 g R acc B q hl early late hr lower slot upper orient b,sharp]

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.paired_credit
