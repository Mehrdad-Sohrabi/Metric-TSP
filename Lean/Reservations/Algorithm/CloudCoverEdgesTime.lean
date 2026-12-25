import CloudCoverGroupedTime
import CloudCoverMarks
import CloudEulerEncoding
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reading a list of selected labels and installing the repairs.
The number of cities is unary and the label table keeps binary
identifiers. All list lengths used as loop bounds are obtained from
the actual lists. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut Flex
set_option maxHeartbeats 1750000
set_option maxRecDepth 8350

abbrev decisionsEnc := encPair nodeCode nodeCode
abbrev SignedRow := ℕ × Grouped × Decisions
abbrev signedRowEnc := encPair encUnary (encPair groupedEnc decisionsEnc)
abbrev signedLinksEnc := encPair encUnary (encPair (encList rowTagEnc) nodeCode)

def repairTour (q : SignedRow) :=
  MetricTSP.eulerShortcut q.1 (repairEdges q.1 q.2.1 q.2.2)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList Cable.tie
  indices MetricTSP.eulerShortcut

theorem coordinates_time :
    ComputableInPolyTime (fun p : ℕ × ℕ => coordinates p.1 p.2)
      (encPair encUnary encNat) pairEnc := by
  have t := beq (binary_add' (Cable.tie_poly.comp (snd encNat pairEnc)) (const 1))
    (fst encNat pairEnc)
  have q := filterWith t (snd encUnary encNat) (indices_poly.comp (fst encUnary encNat))
  exact listGetDWithInput q (const 0) (0,0)

attribute [local irreducible] coordinates

theorem markedLinks_time :
    ComputableInPolyTime (fun p : ℕ × List LinkedRow × List ℕ => markedLinks p.1 p.2.1 p.2.2)
      signedLinksEnc linksCode := by
  have t := contains (fst nodeCode rowTagEnc) (snd nodeCode rowTagEnc).fst'.fst'
  have r := snd encUnary (encPair (encList rowTagEnc) nodeCode)
  have e := coordinates_time.comp ((fst encUnary rowTagEnc).prod
    (snd encUnary rowTagEnc).snd'.fst'.fst')
  exact mapWith e (fst encUnary (encPair (encList rowTagEnc) nodeCode))
    (filterWith t r.snd' r.fst')

theorem missedLinks_time :
    ComputableInPolyTime (fun p : ℕ × List LinkedRow × List ℕ => missedLinks p.1 p.2.1 p.2.2)
      signedLinksEnc linksCode := by
  have z := fst nodeCode rowTagEnc
  have i := (snd nodeCode rowTagEnc).fst'
  have t := bool_not.comp (bool_or' (contains z i.fst') (contains z i.snd'))
  have r := snd encUnary (encPair (encList rowTagEnc) nodeCode)
  have e := coordinates_time.comp ((fst encUnary rowTagEnc).prod (snd encUnary rowTagEnc).snd'.snd')
  exact mapWith e (fst encUnary (encPair (encList rowTagEnc) nodeCode))
    (filterWith t r.snd' r.fst')

theorem markedExtras_time :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => markedExtras p.1 p.2.1 p.2.2)
      (encPair encUnary decisionsEnc) linksCode := by
  have n := fst encUnary decisionsEnc
  have r := snd encUnary decisionsEnc
  have k := binary_range.comp ((length_list encNat).comp r.fst')
  have hit := filterWith (contains (fst nodeCode encNat) (snd nodeCode encNat)) r.snd' k
  have arg := fst (encPair encUnary nodeCode) encNat
  have y := listGetD_binary (encA:=encNat) 0 arg.snd' (snd (encPair encUnary nodeCode) encNat)
  exact mapWith (coordinates_time.comp (arg.fst'.prod y)) (n.prod r.fst') hit

attribute [local irreducible] markedLinks missedLinks markedExtras

theorem repairEdges_time :
    ComputableInPolyTime (fun q : SignedRow => repairEdges q.1 q.2.1 q.2.2)
      signedRowEnc linksCode := by
  have n := fst encUnary (encPair groupedEnc decisionsEnc)
  have a := snd encUnary (encPair groupedEnc decisionsEnc)
  have l := n.prod (a.fst'.fst'.prod a.snd'.fst')
  have r := n.prod (a.fst'.snd'.prod a.snd'.snd')
  have k := (listAppend pairEnc).comp ((markedLinks_time.comp l).prod (markedExtras_time.comp r))
  exact (listAppend pairEnc).comp (k.prod (missedLinks_time.comp l))

theorem repairTour_time
    (time : ComputableInPolyTime (fun q : ℕ × Cable.Rows => MetricTSP.eulerShortcut q.1 q.2)
      (encPair encUnary linksCode) nodeCode) :
    ComputableInPolyTime repairTour signedRowEnc nodeCode :=
  time.comp ((fst encUnary (encPair groupedEnc decisionsEnc)).prod repairEdges_time)

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.repairTour_time
#print axioms Reservations.Paper.DirectedLP.repairEdges_time
