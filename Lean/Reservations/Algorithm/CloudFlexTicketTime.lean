import CloudFlexTicket
import CloudFlexHighTime
import CloudFlexCheapTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary complexity for constructing the list of admissible contacts -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

abbrev ticketCode := encPair sourceTestCode (encPair encRat (encPair encNat nodeCode))
abbrev alternativeCode := encPair encRat rowsOfSides

section
attribute [local irreducible] encUnary encNat encRat encList encPair adjacent listedIn
attribute [local irreducible] allowed lesser cheapArc equalCity

theorem channels_poly : ComputableInPolyTime channels evaluationCode rowsOfSides := by
  have g := id' (encIn:=evaluationCode)
  have p := g.snd'.fst'.fst'
  have r := (ComputableInPolyTime.cons nodeCode).comp (p.snd'.prod (const []))
  have l := (ComputableInPolyTime.cons nodeCode).comp (p.fst'.prod r)
  have block := mapWith (id' (encIn:=sidesCode)) (snd nodesCode nodeCode) (fst nodesCode nodeCode)
  have full := flatMapWith block g.snd'.snd'.snd' l
  exact filterWith adjacent_poly g.fst' full

theorem admitted_poly :
    ComputableInPolyTime (fun p : Ticket × Arc => admitted p.1 p.2)
      (encPair ticketCode sidesCode) encBool := by
  have p := fst ticketCode sidesCode
  have a := snd ticketCode sidesCode
  have g := p.fst'.fst'
  have v := g.fst'
  have n := v.fst'.fst'
  have u := p.snd'.snd'.snd'
  have i := p.snd'.snd'.fst'
  have inside := listedIn_poly.comp ((n.prod g.snd'.fst'.snd'.snd').prod a.snd')
  have arg := n.prod a.fst'
  have begins := equalCity_poly.comp (arg.prod u)
  have normal := bool_and' begins (allowed_poly.comp (p.fst'.prod a))
  have far := bool_and' (equalCity_poly.comp (arg.prod (lesser_poly.comp g))) inside
  have extra := equalCity_poly.comp (arg.prod g.snd'.fst'.fst'.fst')
  have dormant := bool_and' extra (cheapArc_poly.comp (v.prod a))
  exact ComputableInPolyTime.ite (beq i (const 0)) normal
    (ComputableInPolyTime.ite (beq i (const 1)) (bool_not.comp inside)
      (ComputableInPolyTime.ite (beq i (const 2)) far
        (ComputableInPolyTime.ite (beq i (const 3)) begins dormant)))

attribute [local irreducible] channels admitted

theorem alternatives_poly : ComputableInPolyTime alternatives ticketCode alternativeCode := by
  have p := id' (encIn:=ticketCode)
  exact p.snd'.fst'.prod (filterWith admitted_poly p (channels_poly.comp p.fst'.fst'))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.alternatives_poly
