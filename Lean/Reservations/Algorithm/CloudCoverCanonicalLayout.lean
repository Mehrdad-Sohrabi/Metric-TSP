import CloudCoverCanonicalOwners
import CloudCoverCanonicalEvidence
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Only the live edges are sent to the signed join. The endpoint
test, positional enumeration and inclusion into the ordinary rows
have the required semantics for the cographic system. -/
namespace Reservations.Paper.DirectedLP.PhysicalData

def liveWires (s : Sheet) := (full s).filter fun x => !(x.2.1 == x.2.2)

end Reservations.Paper.DirectedLP.PhysicalData

noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

open SignedJoin
namespace Record
variable (P : Record G u)

abbrev Ids := Option (Fin m) ⊕ P.A.Chord
abbrev edgeTable := labels P.A.basis.tree P.A.basis.chord
abbrev EdgesOf := Live P.edgeTable
abbrev embedded := embed P.edgeTable

def physical (i : P.Ids) := P.wire i

theorem physical_id (i) : (P.physical i).1 = P.name i := P.wire_id i

theorem physical_ends (i) : (P.physical i).2 =
    ((P.edgeTable i).1.val,(P.edgeTable i).2.val) := by cases i <;> rfl

theorem physical_inj : Function.Injective P.physical :=
  fun i j h => P.injective ((P.physical_id i).symm.trans
    ((congrArg Prod.fst h).trans (P.physical_id j)))

theorem physical_listing : Lists (full (n,u)) P.physical := P.wire_listing

theorem live_listing :
    Lists (liveWires (n,u)) (fun e : P.EdgesOf => P.physical e.val) := by
  have nd := P.physical_listing.nodup_iff.mpr ((nodup_toList _).map P.physical_inj)
  apply lists_of_nodup (nd.filter _) (fun _ _ h => Subtype.ext (P.physical_inj h))
  intro w
  simp only [List.mem_filter,P.physical_listing.mem_iff,List.mem_map,mem_toList,mem_univ,
    true_and,Bool.not_eq_true',beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨i,rfl⟩,hi⟩
    rw [P.physical_ends] at hi
    exact ⟨⟨i,fun eq => hi (congrArg Fin.val eq)⟩,rfl⟩
  rintro ⟨e,rfl⟩
  rw [P.physical_ends]
  exact ⟨⟨_,rfl⟩,fun eq => e.property (Fin.ext eq)⟩

def layout : Layout (graph P.edgeTable) (n+1) (liveWires (n,u)).length where
  box := Equiv.refl _
  pos := (P.live_listing.number default).choose
  src e := (P.edgeTable e.val).1
  dst e := (P.edgeTable e.val).2
  ends _ := rfl

theorem layout_pos (e : P.EdgesOf) :
    (liveWires (n,u)).getD (P.layout.pos e).val default = P.physical e.val :=
  (P.live_listing.number default).choose_spec e

theorem verified : Physical.Evidence P.D P.edgeTable :=
  P.A.evidence P.ordered P.span P.cut P.del inferInstance inferInstance inferInstance inferInstance

theorem graphic : Parity.Cographic (graph P.edgeTable) P.embedded P.D.raw := P.verified.graphic

theorem distinct : P.D.Distinct := P.verified.distinct
theorem regular : P.D.Regular := P.verified.regular

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.layout_pos
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.graphic
