import CloudAwardSinglePre
import CloudAwardSinglePaired
import CloudAwardRepresented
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
variable (H : FairLaw C μ) (late : Late.Bounds C μ) (B : SlotBounds C μ)
include H late B

theorem paired_gain_of (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i)) (R : Readable C)
    (acc : AcceptFacts C μ) (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q) (counts : (C.δ.scan C.hh).SlotCounts Z N)
    (hz : Z j = .single q)
    (hr : D.Represented (D.mark q.k)) (lower : D.Represented (D.mark q.i)) (b : Bool) :
    33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ C.gain μ j b :=
  H.paired_credit g R acc B q hl early counts hz hr lower
    (H.prices_of late g hb R q hl hr) b

theorem single_high_of (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i)) (R : Readable C)
    (acc : AcceptFacts C μ) (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : (C.δ.scan C.hh).EarlyTests q) (counts : (C.δ.scan C.hh).SlotCounts Z N)
    (hz : Z j = .single q) (b : Bool) :
    33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ C.gain μ j b := by
  by_cases hr : D.Represented (D.mark q.k)
  · by_cases lower : D.Represented (D.mark q.i)
    · exact H.paired_gain_of late B g hb R acc q hl early counts hz hr lower b
    exact H.high_single_of late g hb R acc q hl early counts hz (Or.inr lower) b
  exact H.high_single_of late g hb R acc q hl early counts hz (Or.inl hr) b

theorem represented_rates_of (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i)) (R : Readable C)
    (acc : AcceptFacts C μ) (zero : ZeroFacts C μ) (cat : CatFacts C μ)
    (L : (C.δ.scan C.hh).Allocation) (cnt : (C.δ.scan C.hh).SlotCounts L.Z L.gains.numbers) :
    RepresentedFacts C μ L :=
  H.represented_of_high g hb R acc zero cat L cnt
    (fun _ q hz hl early b => H.single_high_of late B g hb R acc q hl early cnt hz b)

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.single_high_of
