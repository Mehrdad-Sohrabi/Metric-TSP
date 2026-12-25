import CloudFlexWiringInputs
import CloudFlexWiringPairsTime
import CloudKeepCreditTime
import CloudKeepEdgeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary complexity of attachment assembly from city lists -/
namespace Reservations.Paper.Attach
open Flex Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1200000
set_option maxRecDepth 9200

abbrev deleteCode := encPair nodesCode nodesCode
abbrev deletesCode := encList deleteCode
abbrev rawInputCode := encPair (encPair nodesCode rowsOfSides)
    (encPair (encPair rowsOfSides rowsOfSides) deletesCode)
abbrev sourceCode := encPair bookCode linksCode
abbrev findCode := encPair bookCode nodesCode

section
attribute [local irreducible] encNat encUnary encList encPair listedIn indices localLink distinctCells

theorem localNumbers_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Cells => localNumbers p.1.1 p.1.2 p.2)
      findCode nodeCode := by
  have hp := fst findCode encNat
  have hi := snd findCode encNat
  have hu := listGetD_binary (encA:=nodeCode) [] hp.fst'.snd' hi
  have ht := listedIn_poly.comp ((hp.fst'.fst'.prod hp.snd').prod hu)
  have hn := (length_list nodeCode).comp (fst bookCode nodesCode).snd'
  exact filterWith ht id' (binary_range.comp hn)

theorem localPairs_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Sides => localPairs p.1.1 p.1.2 p.2)
      edgeInputCode linksCode := by
  have hn := (length_list nodeCode).comp (fst bookCode rowsOfSides).snd'
  exact filterWith localLink_poly id' (indices_poly.comp hn)

attribute [local irreducible] localNumbers localPairs

theorem logEntry_poly :
    ComputableInPolyTime (fun p : ((ℕ × Cells) × Rows) × Delete =>
      logEntry p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair sourceCode deleteCode) entryCode := by
  have hp := fst sourceCode deleteCode
  have ha := snd sourceCode deleteCode
  have hr := localNumbers_poly.comp (hp.fst'.prod ha.fst')
  have he := localNumbers_poly.comp (hp.fst'.prod ha.snd')
  have hits := contains (fst nodeCode indexCode) (snd nodeCode indexCode).fst'
  exact hr.prod (he.prod (filterWith hits he hp.snd'))

attribute [local irreducible] logEntry

theorem regional_poly :
    ComputableInPolyTime (fun p : ℕ × RegionData => regional p.1 p.2)
      (encPair encUnary rawInputCode) inputCode := by
  have hn := fst encUnary rawInputCode
  have hd := snd encUnary rawInputCode
  have hu := distinctCells_poly.comp (hn.prod hd.fst'.fst')
  have hf := localPairs_poly.comp ((hn.prod hu).prod hd.fst'.snd')
  have hb := localPairs_poly.comp ((hn.prod hu).prod hd.snd'.fst'.fst')
  have hw := localPairs_poly.comp ((hn.prod hu).prod hd.snd'.fst'.snd')
  have hl := mapWith logEntry_poly ((hn.prod hu).prod hw) hd.snd'.snd'
  exact (hu.prod hf).prod (hb.prod hl)

attribute [local irreducible] regional Attach.assemble

theorem linksFrom_poly :
    ComputableInPolyTime (fun p : ℕ × List RegionData => linksFrom p.1 p.2)
      (encPair encUnary (encList rawInputCode)) rowsOfSides := by
  have hn := fst encUnary (encList rawInputCode)
  have hl := snd encUnary (encList rawInputCode)
  exact Attach.assemble_poly.comp (mapWith regional_poly hn hl)

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.linksFrom_poly
