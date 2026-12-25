import CloudJointProgram
import CloudJointMachineTime
import CloudKeepEdgeTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for all omissions in a band -/
namespace Reservations.Paper.Cable
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500

abbrev ticketCode := encPair encNat (encPair linksCode linksCode)
abbrev ticketsCode := encList ticketCode
abbrev bandCode := encPair treeCode (encPair linksCode ticketsCode)
abbrev pairCode := encPair linksCode linksCode
abbrev queueCode := encPair ticketsCode ticketCode

section
attribute [local irreducible] encUnary encNat encList encPair

theorem cables_poly : ComputableInPolyTime cables ticketsCode linksCode := by
  have src := snd encNat pairCode
  exact (flatten indexCode).comp (ComputableInPolyTime.map src.fst')

theorem before_poly :
    ComputableInPolyTime (fun p : Tickets × Ticket => before p.1 p.2) queueCode linksCode := by
  have a := fst ticketCode ticketCode
  have b := snd ticketCode ticketCode
  have src := fst ticketsCode ticketCode
  have t := snd ticketsCode ticketCode
  have old := filterWith (binary_lt' b.fst' a.fst') t src
  exact (listAppend indexCode).comp (t.snd'.snd'.prod (cables_poly.comp old))

attribute [local irreducible] cables before

theorem stagesAt_poly :
    ComputableInPolyTime (fun p : Tickets × Ticket => stagesAt p.1 p.2)
      queueCode stageCode := by
  have links := (snd ticketsCode ticketCode).snd'.fst'
  have last := (listAppend indexCode).comp (links.prod before_poly)
  exact (cons linksCode).comp
    (before_poly.prod ((cons linksCode).comp (last.prod (const []))))

theorem stages_poly : ComputableInPolyTime stages bandCode stageCode := by
  have p := snd treeCode (encPair linksCode ticketsCode)
  exact (cons linksCode).comp (p.fst'.prod (flatMapWith stagesAt_poly p.snd' p.snd'))

theorem canonical_poly :
    ComputableInPolyTime (fun p : ℕ × Rows => canonical p.1 p.2)
      (encPair encUnary linksCode) linksCode := by
  have src := indices_poly.comp (fst encUnary linksCode)
  exact filterWith (contains (fst linksCode indexCode) (snd linksCode indexCode))
    (snd encUnary linksCode) src

theorem distinct_poly : ComputableInPolyTime distinct stageCode stageCode := by
  have left := (fst (encPair stageCode stageCode) linksCode).snd'
  have right := snd (encPair stageCode stageCode) linksCode
  have step : ComputableInPolyTime (fun p : (Stages × Stages) × Rows => addRow p.1.2 p.2)
      (encPair (encPair stageCode stageCode) linksCode) stageCode :=
    ite' (contains left right) left ((cons linksCode).comp (right.prod left))
  have rows : ComputableInPolyTime (fun S : Stages => S) stageCode stageCode := id'
  refine foldlWith_of_bounded_growth (step:=fun _ => addRow)
    rows rows (const []) step rows.polyBounded_length ?_
  intro S state r hr
  have le := length_encList_sublist linksCode (List.singleton_sublist.mpr hr)
  unfold addRow
  split
  · exact Nat.le_add_right _ _
  simp only [stageCode,encList_cons,List.length_append,length_frame,
    encList_nil,List.length_nil] at le ⊢
  omega

attribute [local irreducible] canonical stages distinct select

theorem graphJob_poly : ComputableInPolyTime graphJob bandCode jobCode := by
  have p := fst treeCode (encPair linksCode ticketsCode)
  have ticket := (snd treeCode (encPair linksCode ticketsCode)).snd'
  have count := (length_list nodeCode).comp p.fst'
  have links := (listAppend indexCode).comp (p.snd'.prod (cables_poly.comp ticket))
  exact (p.fst'.prod links).prod
    (distinct_poly.comp (mapWith canonical_poly count stages_poly))

theorem omissions_poly : ComputableInPolyTime omissions bandCode linksCode := by
  have selected := select_poly.comp graphJob_poly
  have links := cables_poly.comp (snd treeCode (encPair linksCode ticketsCode)).snd'
  have rows := (fst treeCode (encPair linksCode ticketsCode)).snd'
  have p := fst pairCode indexCode
  have e := snd pairCode indexCode
  exact filterWith (bool_or' (bool_not.comp (contains p.fst' e)) (contains p.snd' e))
    (selected.prod links) rows

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.omissions_poly
