import CloudAwardSingleCredit
import CloudAwardEmpty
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


open SelectiveScan
variable {Z : D.Family} {N : J → Totals}


namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem high_upper (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i)) (R : Readable C)
    (acc : AcceptFacts C μ) (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q) (counts : (C.δ.scan C.hh).SlotCounts Z N)
    (hz : Z j = .single q) (hu : ¬D.Represented (D.mark q.k)) (b : Bool) :
    33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ C.gain μ j b := by
  apply count_shiftP (counts.unrep j q hz hl hu) (g₀:=39/256) (by norm_num [Signed.T])
  exact H.credit_bound g hb R acc q hl early hu (fun hd =>
    Award.unrep_subset H g hb hd q.k q.c hu (activeOpp C q) (filter_subset _ _)) b

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.high_upper
