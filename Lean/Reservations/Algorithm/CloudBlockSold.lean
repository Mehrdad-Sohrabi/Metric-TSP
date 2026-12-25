import CloudFlexPresented
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # From the local quote theorem to the path ledger

The policy only executes on lists of genuine prior copies. For an
ill-formed list the ledger asks only for the two abstract inequalities.
They follow by encoding that same multiset with a fresh list. -/
noncomputable section
namespace Reservations.Paper.Basis.Retail
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule Grid Grid.PriceFamily Cable Route Sections
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {R : d.Region} {e : Sections.Entry} {G : Edges (n+1)} {es : Rows}
    {P : PriceFamily L (L.quoted (paperChords L))} {A : P.Directions}
    {base : Supplier} {task : d.Region → Sections.Entry}

theorem encode_edges {m : ℕ} (G : Edges m) : ∃ es, Copies G es := by
  induction G using Multiset.induction_on with
  | empty => exact ⟨[],.nil⟩
  | cons e _ ih =>
    obtain ⟨es,h⟩ := ih
    induction e using Sym2.ind with
    | _ u v => exact ⟨_,.cons u v h⟩

def Correct (base : Supplier) (P : PriceFamily L (L.quoted (paperChords L)))
    (A : P.Directions) :=
  ∀ R e, EntryFor P A R e → ∀ G es, Copies G es →
    Compliant base P A R e G es

def Outputs (f : Sections.Entry → Rows → Slip)
    (P : PriceFamily L (L.quoted (paperChords L))) (A : P.Directions) : Prop :=
  ∀ R e, EntryFor P A R e → ∀ G es, Copies G es →
    ∃ a : (P.search R).Answer (A R) G,
      (∑ J ∈ (L.localPlan R).blocks.blocks, R.price*(P.search R).improved (A R) G J) ≤ a.gain ∧
      R.price*(∑ J ∈ (L.localPlan R).blocks.blocks, (P.search R).bestOffer (A R) G J) +
        R.price*(Column.B:ℝ)*(A R).endCharge G (copies a.edges a.index) +
        (∑ J ∈ (L.localPlan R).blocks.blocks, (P.search R).extraBid (A R) G J
          ((P.search R).request (A R) G J)) ≤ a.gain ∧
      Codes a.kit (f e es)

theorem Outputs.bids {f : Sections.Entry → Rows → Slip} (ok : Outputs f P A)
    (h : ∀ R, EntryFor P A R (task R)) : Bids f task P A := by
  intro R G es
  by_cases copy : Copies G es
  · obtain ⟨a,h₁,h₂,codes⟩ := ok R _ (h R) G es copy
    exact ⟨a,h₁,h₂,fun _ => codes⟩
  obtain ⟨es',hc⟩ := encode_edges G
  obtain ⟨a,h₁,h₂,_⟩ := ok R _ (h R) G es' hc
  exact ⟨a,h₁,h₂,fun p => (copy p).elim⟩

theorem Correct.outputs (good : Correct base P A)
    (order : ∀ R G, Canonical (A R) G) : Outputs (sell base) P A := by
  intro R e h G es copy
  exact sell_spec h copy (order R G) (good R e h G es copy) ((P.search R).request (A R) G)

theorem Correct.bids (good : Correct base P A) (order : ∀ R G, Canonical (A R) G)
    (h : ∀ R, EntryFor P A R (task R)) : Bids (sell base) task P A :=
  (good.outputs order).bids h

end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Retail.Correct.bids
