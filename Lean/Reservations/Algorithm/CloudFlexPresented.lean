import CloudFlexForkTime
import CloudKeepPivot
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Comparing and selecting one priced alternative per regional block

Only the ordinary supplier inspects the chosen soft response. Both additional
families read the same tracked labels and the same prior incidence list.
The requested credit is never an input to this program.
-/
namespace Reservations.Paper.Basis.Retail
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule Grid Grid.PriceFamily SmallCut Flex Flex.Measure Cable Route
open Sections Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3000000
set_option maxRecDepth 12700

abbrev Supplier := Sections.Entry → Rows → Sections.Block → Quote

def display (base : Supplier) (e : Sections.Entry) (es : Rows) (b : Sections.Block) : Display :=
  table e.1.1 b.1 b.2.1 es (Sections.edits e es) (base e es b)

def present (base : Supplier) (e : Sections.Entry) (es : Rows) :=
  e.2.map (display base e es)

def sell (base : Supplier) (e : Sections.Entry) (es : Rows) :=
  finish (present base e es)

def Timed (base : Supplier) :=
  ComputableInPolyTime (fun p : (Sections.Entry × Rows) × Sections.Block =>
    base p.1.1 p.1.2 p.2) Sections.askEnc quoteCode

section
attribute [local irreducible] encList encPair encRat encNat encBool encUnary
attribute [local irreducible] Sections.edits table
variable {base : Supplier}

theorem display_poly (h : Timed base) :
    ComputableInPolyTime (fun p : (Sections.Entry × Rows) × Sections.Block =>
      display base p.1.1 p.1.2 p.2) Sections.askEnc displayEnc := by
  have z := fst Sections.queryEnc Sections.blockEnc
  have b := snd Sections.queryEnc Sections.blockEnc
  have w := (z.fst'.fst'.fst'.prod b.fst').prod b.snd'.fst'
  unfold Timed at h
  exact table_poly.comp (((w.prod z.snd').prod (Sections.edits_poly.comp z)).prod h)

attribute [local irreducible] display

theorem present_poly (h : Timed base) :
    ComputableInPolyTime (fun p : Sections.Entry × Rows => present base p.1 p.2)
      Sections.queryEnc (encList displayEnc) :=
  mapWith (display_poly h) id' (fst Sections.entryEnc linksCode).snd'

theorem sell_poly (h : Timed base) :
    ComputableInPolyTime (fun p : Sections.Entry × Rows => sell base p.1 p.2)
      Sections.queryEnc slipCode :=
  finish_poly.comp (present_poly h)

end

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {R : d.Region} {e : Sections.Entry} {G : Edges (n+1)} {es : Rows}
    {P : PriceFamily L (L.quoted (paperChords L))} {A : P.Directions}
    {base : Supplier}

def Compliant (base : Supplier) (P : PriceFamily L (L.quoted (paperChords L)))
    (A : P.Directions) (R : d.Region) (e : Sections.Entry) (G : Edges (n+1)) (es : Rows) :=
  ∀ J ∈ (L.localPlan R).blocks.blocks, ∀ b, Named (P.search R) (A R) J b →
    Standard (P.search R) (A R) G J (base e es b)

theorem present_spec (h : EntryFor P A R e) (copy : Copies G es)
    (order : Canonical (A R) G) (hb : Compliant base P A R e G es)
    (z : Finset (Piece (n+1)) → ℝ) :
    Presented (P.search R) (A R) G z (present base e es) := by
  obtain ⟨σ,hi⟩ := h.info
  obtain ⟨I,f,nd,eq,ls,ok⟩ := h.division
  have he := (h.edits_spec copy order).2
  refine ⟨I,display base e es ∘ f,nd,eq,?_,?_⟩
  · rw [present,ls,List.map_map]
  intro J hj
  exact window_spec (z:=e.1.1) hi h.size (ok J hj).read hj (ok J hj).tree copy he
    (hb J hj (f J) (ok J hj)) (z J)

theorem sell_spec (h : EntryFor P A R e) (copy : Copies G es)
    (order : Canonical (A R) G) (hb : Compliant base P A R e G es)
    (z : Finset (Piece (n+1)) → ℝ) :
    ∃ a : (P.search R).Answer (A R) G,
      (∑ J ∈ (L.localPlan R).blocks.blocks, R.price*(P.search R).improved (A R) G J) ≤ a.gain ∧
      R.price*(∑ J ∈ (L.localPlan R).blocks.blocks, (P.search R).bestOffer (A R) G J) +
        R.price*(Column.B:ℝ)*(A R).endCharge G (copies a.edges a.index) +
        (∑ J ∈ (L.localPlan R).blocks.blocks, (P.search R).extraBid (A R) G J (z J)) ≤ a.gain ∧
      Codes a.kit (sell base e es) := by
  let : Nonempty (Label (n+1)) := ⟨s(0,0)⟩
  exact (P.search R).presented_bids (A R) G z (present_spec h copy order hb z)

end
end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Retail.sell_poly
#print axioms Reservations.Paper.Basis.Retail.sell_spec
