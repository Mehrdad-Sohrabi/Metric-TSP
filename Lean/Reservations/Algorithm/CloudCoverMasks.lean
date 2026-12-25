import CloudCoverMarks
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Witness of an even graph meeting the signed price target. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Cover.CycleTree RecursiveTSP.Pricing Purchase
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 6700


variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {x : Decisions} {b : Choice (Fin m) K}
    {least : Fin m → Edge n} {c : Vec n} {budget : ℝ}

inductive Selected (c : Vec n) (u : Grouped) (x : Decisions) (budget : ℝ) : Prop where
  | ofRows {m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K} {b : Choice (Fin m) K}
      (r : ReadsDecisions G u x b) (hl : G.Loopless) (hs : Spans G Set.univ)
      (even : ∀ v, Even (mdeg (G.used b) v)) (value : 2*G.minimum c - G.score c b ≤ budget)


end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.Selected
