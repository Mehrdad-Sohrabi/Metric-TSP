import CloudWallEarly
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Running time for the inexpensive positive-contact tests -/
namespace Reservations.Paper.Due
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Flex Flex.Measure Cable SmallCut
set_option maxHeartbeats 1850000
set_option maxRecDepth 9200
abbrev atCode := encPair evaluationCode nodeCode
abbrev withVertexCode := encPair evaluationCode encUnary

section
attribute [local irreducible] encPair encList encRat encNat encUnary link

theorem threshold_poly : ComputableInPolyTime threshold evaluationCode encRat :=
  rat_mul' (rat_mul' (const (1 + Column.u)) (id' (encIn:=evaluationCode)).fst'.snd')
    (const (1 + 0.025))

attribute [local irreducible] threshold

theorem across_poly :
    ComputableInPolyTime (fun p : (Evaluation × ℕ) × ℕ => across p.1.1 p.1.2 p.2)
      (encPair withVertexCode encUnary) encBool := by
  have p := fst withVertexCode encUnary
  have v := snd withVertexCode encUnary
  have j := unary_to_binary.comp v
  have a := p.fst'.snd'.fst'.fst'
  have ends := bool_or' (contains a.fst' j) (contains a.snd' j)
  have x := p.fst'.fst'.fst'
  have c := edge_poly x.fst' x.snd'.fst' p.snd' v
  have low := rat_le' c (threshold_poly.comp p.fst')
  exact bool_and' ends (bool_and' (bool_not.comp (decide_eq' p.snd' v)) low)

attribute [local irreducible] across

theorem inexpensive_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => inexpensive p.1 p.2)
      atCode encBool := by
  have g := fst atCode encUnary
  have u := snd atCode encUnary
  have test := seesWith across_poly (g.fst'.prod u)
    (ComputableInPolyTime.range.comp g.fst'.fst'.fst'.fst')
  have hit := bool_and' (contains g.snd' (unary_to_binary.comp u)) test
  exact seesWith hit id' (ComputableInPolyTime.range.comp (fst evaluationCode nodeCode).fst'.fst'.fst')

theorem vicinity_poly : ComputableInPolyTime vicinity evaluationCode nodesCode :=
  filterWith inexpensive_poly id' (id' (encIn:=evaluationCode)).snd'.snd'.snd'

theorem weight_poly :
    ComputableInPolyTime (fun p : Evaluation × Cell => weight p.1 p.2)
      atCode encRat := by
  have p := fst evaluationCode nodeCode
  have v := snd evaluationCode nodeCode
  have a := p.snd'.fst'.fst'
  exact rat_add' (link_poly.comp (p.fst'.prod (a.fst'.prod v)))
    (link_poly.comp (p.fst'.prod (a.snd'.prod v)))
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.vicinity_poly
#print axioms Reservations.Paper.Due.weight_poly
