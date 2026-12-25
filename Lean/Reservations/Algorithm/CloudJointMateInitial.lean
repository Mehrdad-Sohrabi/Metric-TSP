import CloudJointMatePlayTime
import CloudJointRefundExtraTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Build the spoke forest, internal trees, and retained initial core
at one rational threshold, then execute the arc switches and parity pass. -/

namespace Reservations.Paper.Cable.Mate.Post
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
open Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2250000
set_option maxRecDepth 12000
set_option quotPrecheck false

def purchasesAt (b : Due.Trial) := Due.purchases b.1.1.1.1 (Due.entries b)

def basis (b : Due.Trial) :=
  Refund.core (Refund.make b (purchasesAt b)) (Due.edits b (Due.entries b))

def setup (b : Due.Trial) : Frame :=
  ((((b,Due.entries b),basis b),Due.agenda b (Due.entries b)),ordinary b.1 (purchasesAt b))

def output (step : Pulse) (b : Due.Trial) :=
  finish b (Due.entries b) (purchasesAt b) (Due.agenda b (Due.entries b)) (play step (setup b))

noncomputable section
open scoped Classical
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {Y : Forest} {es : Rows}
  {b : Due.Trial} {E agenda : List Due.Entry}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {Z : ℤ → Piece (n+1) → Labels (n+1)}

variable {rx : RationalData x} {step : Pulse}
attribute [local irreducible] Due.entries Due.agenda Due.edits Due.purchases
  Refund.core ordinary play finish
  Assembly.Discount.levels Assembly.Discount.activeSpokes

local notation "ℱ" => family (Assembly.Discount.levels L rx) A hh hc hT
local notation "ℛ" => Quotient.cartRun (Assembly.Discount.levels L rx) A hh hT W hc Z
  (cart (Assembly.Discount.levels L rx) A hh W)

theorem core_spec (stock : Due.Stock (Assembly.Discount.levels L rx) A hh (Due.entries b))
    (ok : OldRows.Good W b.1)
    (ready : Refund.Ready W rx A hh (Refund.make b (purchasesAt b)))
    (v : Assembly.Discount.Cutoff.Valid (ℱ) Z)
    (ed : Copies ((ℱ).edited Z) (Due.edits b (Due.entries b))) :
    Copies (ℛ v).extra.core (basis b) := by
  have spokes : Copies (forestEdges (Assembly.Discount.levels L rx) A hh)
      ((purchasesAt b).map fun y => y.2.2) := by
    rw [purchasesAt,ok.count]
    exact stock.copies
  exact ready.core_of_stock hc hT stock v ed spokes

end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.core_spec
