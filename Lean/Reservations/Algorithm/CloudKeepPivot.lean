import CloudKeepBreakTime
import CloudKeepEditTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Locating the edit of each block in a regional record

The incoming list records all copies, including duplicates.  At most one
of the least-city edits lies in any block.
-/
namespace Reservations.Paper.Basis.Sections
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Grid Grid.PriceFamily Bands Region.Schedule SmallCut Flex Flex.Measure ScanPrice Cable
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
set_option quotPrecheck false

def edits (e : Entry) (es : Rows) : Cells :=
  selectedEdits e.1.1.1.1 e.2 es

def inBlock (n : ℕ) (M : Cells) (b : Block) : Cells :=
  M.filter (listedIn n b.1)

def pivots (e : Entry) (es : Rows) (b : Block) : Cells :=
  inBlock e.1.1.1.1.1.1.1 (edits e es) b

abbrev queryEnc := encPair entryEnc linksCode
abbrev askEnc := encPair queryEnc blockEnc

section
attribute [local irreducible] encNat encRat encUnary encList encPair listedIn selectedEdits

theorem edits_poly :
    ComputableInPolyTime (fun p : Entry × Rows => edits p.1 p.2) queryEnc nodesCode := by
  have e := fst entryEnc linksCode
  exact selectedEdits_poly.comp (e.fst'.fst'.fst'.fst'.prod (e.snd'.prod (snd entryEnc linksCode)))

attribute [local irreducible] edits

theorem pivots_poly :
    ComputableInPolyTime (fun p : (Entry × Rows) × Block => pivots p.1.1 p.1.2 p.2)
      askEnc nodesCode := by
  have p := fst queryEnc blockEnc
  have n := p.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'
  exact filterWith listedIn_poly (n.prod (snd queryEnc blockEnc).fst') (edits_poly.comp p)
end

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {R : d.Region} {e : Entry} {G : Edges (n+1)} {es : Rows}
    {P : PriceFamily L (L.quoted (paperChords L))} {A : P.Directions}
    {J : Finset (Piece (n+1))} {b : Block}

theorem EntryFor.edits_spec (h : EntryFor P A R e) (copy : Copies G es)
    (order : Canonical (A R) G) :
    ((edits e es).map (members (n+1))).Nodup ∧ reads (n+1) (edits e es) = (A R).edits G := by
  obtain ⟨σ,a⟩ := h.info
  let F := e.1.1.1.1
  have eq : e.1.1.1.1 = (((n+1,F.1.1.2),F.1.2),F.2) := by
    dsimp [F]
    rw [←h.size]
  rw [edits,eq]
  exact Sections.edits_spec h.division copy a.status a.final order

theorem EntryFor.pivots_spec (h : EntryFor P A R e) (copy : Copies G es)
    (order : Canonical (A R) G) (hb : Named (P.search R) (A R) J b) :
    ((pivots e es b).map (members (n+1))).Nodup ∧
      reads (n+1) (pivots e es b) = J ∩ (A R).edits G := by
  obtain ⟨nd,eq⟩ := h.edits_spec copy order
  rw [pivots,h.size,inBlock]
  refine ⟨nd.sublist (List.filter_sublist.map _),?_⟩
  rw [←eq,←hb.read]
  ext X
  rw [mem_inter,reads_iff]
  constructor
  · rintro ⟨U,hU,rfl⟩
    obtain ⟨hu,hit⟩ := List.mem_filter.mp hU
    exact ⟨reads_iff.mpr ((listedIn_iff ..).mp hit),reads_iff.mpr ⟨U,hu,rfl⟩⟩
  rintro ⟨hx,hy⟩
  obtain ⟨U,hU,rfl⟩ := reads_iff.mp hy
  exact ⟨U,List.mem_filter.mpr ⟨hU,(listedIn_iff ..).mpr (reads_iff.mp hx)⟩,rfl⟩

theorem EntryFor.pivots_cases (h : EntryFor P A R e) (copy : Copies G es)
    (order : Canonical (A R) G) (hb : Named (P.search R) (A R) J b)
    (hj : J ∈ (L.localPlan R).blocks.blocks) :
    (pivots e es b = [] ∧ ¬(J ∩ (A R).edits G).Nonempty) ∨
      ∃ U, pivots e es b = [U] ∧ J ∩ (A R).edits G = {members (n+1) U} := by
  obtain ⟨nd,eq⟩ := h.pivots_spec copy order hb
  have size := (A R).one_per_block G hj
  rw [←eq,reads,List.toFinset_card_of_nodup nd,List.length_map] at size
  rw [←eq]
  generalize pivots e es b = K at size ⊢
  match K with
  | [] => exact .inl ⟨rfl,by simp [reads]⟩
  | [U] => exact .inr ⟨U,rfl,by simp [reads]⟩
  | _ :: _ :: _ => simp at size

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.pivots_poly
#print axioms Reservations.Paper.Basis.Sections.EntryFor.pivots_cases
