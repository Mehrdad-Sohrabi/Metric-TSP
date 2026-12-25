import CloudBlockSold
import CloudFlexReduced
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Regional replies and the price of the complete path computation

The same representative of a soft quote must be taken for two histories
with the same cut parities. The machine stores the reduced list of prior
edges at every stage. -/
namespace Reservations.Paper.Basis.Retail
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule Grid Grid.PriceFamily Cable Route Sections
open MetricTSP Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3800000
set_option maxRecDepth 14500
set_option quotPrecheck false

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {R : d.Region} {e : Sections.Entry} {G : Edges (n+1)} {es : Rows}
    {P : PriceFamily L (L.quoted (paperChords L))} {A : P.Directions}
    {base : Supplier} {task : d.Region → Sections.Entry}

def Stable (base : Supplier) := ∀ e es, Depends base e es

theorem Correct.compressed (good : Correct base P A) (stable : Stable base)
    (order : ∀ R G, Canonical (A R) G) : Outputs (reduced base) P A := by
  intro R e h G es copy
  exact reduced_spec h copy (order R G) (good R e h G es copy)
    (stable e es) ((P.search R).request (A R) G)

def Ready (base : Supplier) (L : d.Schedules hx) : Prop :=
  ∀ (P : PriceFamily L (L.quoted (paperChords L))) (A : P.Directions),
    P.admissible A → (∀ R, (A R).Saturated) → (∀ R, (A R).AllShares) →
      (∀ R, (A R).Parallel) → Correct base P A

def Ordered (L : d.Schedules hx) :=
  ∀ (P : PriceFamily L (L.quoted (paperChords L))) (A : P.Directions) R G, Canonical (A R) G

theorem Ready.bids (good : Ready base L) (stable : Stable base) (order : Ordered L)
    (P : PriceFamily L (L.quoted (paperChords L))) (A : P.Directions) (f : d.Region → Sections.Entry)
    (fund : P.admissible A) (sat : ∀ R, (A R).Saturated) (all : ∀ R, (A R).AllShares)
    (par : ∀ R, (A R).Parallel) (h : ∀ R, EntryFor P A R (f R)) :
    Bids (reduced base) f P A :=
  ((good P A fund sat all par).compressed stable (order P A)).bids h

end
end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Retail.Ready.bids
