import CloudCoverCanonicalReads
import CloudCoverFairTrial
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Read the selected ordinary row identifiers back into the original
two printed direction lists, preserving all positions of extras. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Fair

def decode (u : Grouped) (z : Bits) : Decisions :=
  ((u.1.filter (fun t => z.contains (primary t.1.1))).map (fun t => t.1.1),
    (List.range u.2.length).filter fun i => z.contains (other i))

end Reservations.Paper.DirectedLP.PhysicalData

noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

open Fair Fair.Search
namespace Record
variable (P : Record G u) {z : Bits} {d : Prices n} {y : ((P.A.Chord → F) →ₗ[F] F)}

theorem decoded_first (i : Dir (Fin m)) :
    (decode u z).1.contains (P.d i+1) = z.contains (primary (P.d i+1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decode,List.contains_iff_mem,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨v,⟨_,h⟩,e⟩; rw [←e]; exact h
  intro h
  exact ⟨_,⟨P.rows.mem_iff.mpr (List.mem_map.mpr ⟨i,by simp,rfl⟩),h⟩,rfl⟩

theorem decoded_second (k : K) :
    (decode u z).2.contains (P.pos k).val = z.contains (other (P.pos k).val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decode,List.contains_iff_mem,List.mem_filter,List.mem_range]
  exact and_iff_right (P.pos k).isLt

theorem selected_tag (h : Encoded P.D (P.row d) z y) (i : P.Ids) :
    z.contains (P.tag i) = asBool (y (P.D.raw i)) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  change (P.row d i).1 ∈ z ↔ _
  rw [h]
  rcases Parity.binary (y (P.D.raw i)) with e|e <;> simp [asBool,e]

def decisions (h : Encoded P.D (P.row d) z y) :
    ReadsDecisions G u (decode u z) (P.R.read (asBool ∘ y)) where
  dir := P.d
  inj := P.inj
  rows := P.rows
  pos := P.pos
  price := P.extra
  selected := by
    rintro ⟨i,_|_⟩ <;> rw [P.decoded_first]
    · exact P.selected_tag h (.inl (some i))
    exact P.selected_tag h (.inr (.inl i))
  extra := by
    intro k
    rw [P.decoded_second]
    have e := P.selected_tag h (.inr (.inr (P.auxiliary k)))
    rw [P.extra_raw] at e
    exact e

theorem chosen_even (y : ((P.A.Chord → F) →ₗ[F] F)) (v : Fin n) :
    Even (mdeg (G.used (P.R.read (asBool ∘ y))) v) := by
  obtain ⟨L,hL⟩ := functional_mask y
  have eq : asBool ∘ y = Cover.mask CycleTree.column L := funext fun i => (hL i).symm
  rw [eq]
  exact G.even_mask P.R CycleTree.column (P.A.even P.off P.span P.cut) L v

theorem chosen_marks (y : ((P.A.Chord → F) →ₗ[F] F)) (i : Fin m) :
    (asBool ∘ y) (P.R.mark i) = ((asBool ∘ y) (P.R.left i) ^^ (asBool ∘ y) (P.R.right i)) := by
  obtain ⟨L,hL⟩ := functional_mask y
  have eq : asBool ∘ y = Cover.mask CycleTree.column L := funext fun j => (hL j).symm
  rw [eq]
  exact mask_mark P.R CycleTree.column (at_mark _ _ _ _ _) L i

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.decisions
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.chosen_even
