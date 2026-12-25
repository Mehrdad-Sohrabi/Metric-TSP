import CloudFlexPresented
import CloudFlexParity
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Uniform size bound for all responses, independent of previous history

Only parities enter the selection of ordinary and pendant offers. Replacing
the history by its ordered-pair parity table makes each output polynomially
bounded in the current entry even for malformed inputs.
-/
namespace Reservations.Paper.Basis.Sections
open Cable

theorem edits_eq (e : Entry) {es es' : Rows} (h : ∀ X, Cable.odd X es = Cable.odd X es') :
    edits e es = edits e es' := by
  have eq : (fun U => Cable.odd U es) = (fun U => Cable.odd U es') := funext h
  rw [edits,selectedEdits,blockedOwners,eq]
  rfl

theorem pivots_eq (e : Entry) (b : Block) {es es' : Rows}
    (h : ∀ X, Cable.odd X es = Cable.odd X es') :
    pivots e es b = pivots e es' b := by
  rw [pivots,pivots,edits_eq e h]

end Reservations.Paper.Basis.Sections

namespace Reservations.Paper.Basis.Pendant
open Flex Flex.Measure ScanPrice Cable

theorem offers_eq (z : Tender) (K : Cells) (D : List Row) (quiet : Bool) {es es' : Rows}
    (h : ∀ X, Cable.odd X es = Cable.odd X es') :
    offers z K D es quiet = offers z K D es' quiet := by
  have eq : tendered (z,D) es = tendered (z,D) es' := by
    funext a
    simp only [tendered,order,h]
  rw [offers,offers,eq]

end Reservations.Paper.Basis.Pendant

namespace Reservations.Paper.Basis.Retail
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule Grid Grid.PriceFamily SmallCut Flex Flex.Measure Cable Route
open Sections Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2300000
set_option maxRecDepth 12600

def reduced (base : Supplier) (e : Sections.Entry) (es : Rows) :=
  sell base e (Parity.normalize e.1.1.1.1.1.1.1 es)

def Depends (base : Supplier) (e : Sections.Entry) (es : Rows) : Prop :=
  ∀ es', (∀ X, Cable.odd X es' = Cable.odd X es) → ∀ b, base e es' b = base e es b

variable {base : Supplier} {e : Sections.Entry} {es : Rows}

theorem sell_eq (hp : Depends base e es) {es' : Rows}
    (he : ∀ X, Cable.odd X es' = Cable.odd X es) :
    sell base e es' = sell base e es := by
  have eq : display base e es' = display base e es := by
    funext b
    rw [display,display,hp es' he b,Sections.edits_eq e he,table,table,
      Pendant.offers_eq _ _ _ _ he]
  rw [sell,sell,present,present,eq]

section
attribute [local irreducible] encList encPair encRat encNat encBool encUnary
attribute [local irreducible] sell

theorem city_bound_poly :
    ComputableInPolyTime (fun e : Sections.Entry => e.1.1.1.1.1.1.1)
      Sections.entryEnc encUnary :=
  (id' (encIn:=Sections.entryEnc)).fst'.fst'.fst'.fst'.fst'.fst'.fst'

theorem reduced_poly (ht : Timed base) :
    ComputableInPolyTime (fun p : Sections.Entry × Rows => reduced base p.1 p.2)
      Sections.queryEnc slipCode := by
  have d := fst Sections.entryEnc linksCode
  exact (sell_poly ht).comp (d.prod (Parity.normalize_poly.comp
    ((city_bound_poly.comp d).prod (snd Sections.entryEnc linksCode))))

theorem reduced_limited (ht : Timed base) :
    Limited Sections.entryEnc (reduced base) := by
  have domain := (id' (encIn:=Sections.entryEnc)).prod
    (Parity.domain_poly.comp city_bound_poly)
  obtain ⟨c,d,size⟩ := (sell_poly ht).polyBounded_length.exists_le
  refine ⟨_,(PolyBounded.const c).mul ((domain.polyBounded_length.add (.const 1)).pow d),?_⟩
  intro e es
  refine (size (e,Parity.normalize e.1.1.1.1.1.1.1 es)).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ _) _))
  have sub : List.Sublist (Parity.normalize e.1.1.1.1.1.1.1 es) (Parity.domain e.1.1.1.1.1.1.1) :=
    List.filter_sublist
  have h := length_encList_sublist indexCode sub
  simp only [Sections.queryEnc,linksCode,Function.comp_apply,length_encPair]
  omega

end

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {R : d.Region} {G : Edges (n+1)}
    {P : PriceFamily L (L.quoted (paperChords L))} {A : P.Directions}

theorem reduced_eq (h : EntryFor P A R e) (copy : Copies G es) (hp : Depends base e es) :
    reduced base e es = sell base e es := by
  rw [reduced,h.size]
  exact sell_eq hp (Parity.odd_eq copy)

theorem reduced_spec (h : EntryFor P A R e) (copy : Copies G es)
    (order : Canonical (A R) G) (hb : Compliant base P A R e G es)
    (hp : Depends base e es) (z : Finset (Piece (n+1)) → ℝ) :
    ∃ a : (P.search R).Answer (A R) G,
      (∑ J ∈ (L.localPlan R).blocks.blocks, R.price*(P.search R).improved (A R) G J) ≤ a.gain ∧
      R.price*(∑ J ∈ (L.localPlan R).blocks.blocks, (P.search R).bestOffer (A R) G J) +
        R.price*(Column.B:ℝ)*(A R).endCharge G (copies a.edges a.index) +
        (∑ J ∈ (L.localPlan R).blocks.blocks, (P.search R).extraBid (A R) G J (z J)) ≤ a.gain ∧
      Codes a.kit (reduced base e es) := by
  rw [reduced_eq h copy hp]
  exact sell_spec h copy order hb z

end
end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Retail.reduced_poly
#print axioms Reservations.Paper.Basis.Retail.reduced_limited
#print axioms Reservations.Paper.Basis.Retail.reduced_spec
