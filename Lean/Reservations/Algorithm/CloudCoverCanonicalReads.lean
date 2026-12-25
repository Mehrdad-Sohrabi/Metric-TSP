import CloudCoverCanonicalBook
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The wire names and positions induce all three enumerations
required by the signed comparisons. -/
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
variable (P : Record G u)

theorem link_eq (d : Prices n) (e : P.EdgesOf) :
    printLink (input d,u) (P.layout.pos e).val =
      (((P.layout.pos e).val,((P.layout.box (P.layout.src e)).val,(P.layout.box (P.layout.dst e)).val)),
       P.row d (P.embedded e)) := by
  have eq : sheet (input d,u) = (n,u) := rfl
  unfold printLink
  rw [eq]
  dsimp only
  rw [P.layout_pos,P.physical_ends]
  rfl

theorem links_read (d : Prices n) :
    Lists (book (input d,u)).2.2 (fun e =>
      (((P.layout.pos e).val,((P.layout.box (P.layout.src e)).val,(P.layout.box (P.layout.dst e)).val)),
       P.row d (P.embedded e))) := by
  have h := (lists_range P.layout.pos).map (printLink (input d,u))
  simp only [P.link_eq] at h
  exact h

theorem reads (d : Prices n) :
    Reads (book (input d,u)) P.D P.posOwner P.layout P.embedded
      (P.D.ordinary (P.free d) (P.high d) (P.secondSlot d)) (P.markCost d) (P.row d) (P.own d) := by
  rw [P.bill_ordinary]
  refine ⟨?_,rfl,P.physical_listing.map (printRow (input d,u)),
    (lists_range P.posOwner).map (printOwner (input d,u)),P.links_read d,
    P.tag_inj,fun i => P.physical_form i,P.weight_read d,?_,?_,?_,?_⟩
  · exact congrArg (· + (owners (n,u)).length) P.width_eq
  · intro j; rw [P.owner_read]
  · intro j; rw [P.owner_read]; exact P.aggregate_eq d _
  · intro j; rw [P.owner_read]
  · intro j; rw [P.owner_read]

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.reads
