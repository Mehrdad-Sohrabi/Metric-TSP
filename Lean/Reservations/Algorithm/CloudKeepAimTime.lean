import CloudKeepAim
import CloudKeepDistrictTime
import CloudSoftAccessTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary complexity of oriented test generation -/
namespace Reservations.Paper.Basis.Sections
open Flex Flex.Measure ScanPrice Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 530000
set_option maxRecDepth 9800

abbrev arcsEnc := encList sidesCode
abbrev panelEnc := encPair historyCode (encPair nodesCode arcsEnc)
abbrev tryEnc := encPair panelEnc sidesCode
abbrev callEnc := encPair panelEnc rowEnc
abbrev originEnc := encPair historyCode (encPair nodesCode rollEnc)
abbrev blockEnc := encPair nodesCode (encPair rollEnc arcsEnc)

section
attribute [local irreducible] encNat encRat encUnary encList encPair listedIn equalCity avoids
attribute [local irreducible] Measure.adjacent Ribbon.adjacent Ribbon.access ordinary passes

theorem highDegree_poly :
    ComputableInPolyTime (fun p : (Try × Cell) × Cell => highDegree p.1.1 p.1.2 p.2)
      (encPair (encPair tryEnc nodeCode) nodeCode) encBool := by
  have p := fst (encPair tryEnc nodeCode) nodeCode
  have k := snd (encPair tryEnc nodeCode) nodeCode
  have a := p.fst'.snd'
  have g := p.fst'.fst'
  have n := g.fst'.fst'.fst'.fst'.fst'
  have term := n.prod k
  have graph := Ribbon.adjacent_poly.comp ((n.prod g.snd'.snd').prod (a.fst'.prod k))
  exact bool_and' graph (bool_and' (bool_not.comp (equalCity_poly.comp (term.prod a.snd')))
    (bool_not.comp (equalCity_poly.comp (term.prod p.snd'))))

theorem misses_poly :
    ComputableInPolyTime (fun p : (Try × Cells) × Cell => misses p.1.1 p.1.2 p.2)
      (encPair (encPair tryEnc nodesCode) nodeCode) encBool := by
  have p := fst (encPair tryEnc nodesCode) nodeCode
  have w := snd (encPair tryEnc nodesCode) nodeCode
  have a := p.fst'.snd'
  have v := p.fst'.fst'.fst'.fst'.fst'
  have n := v.fst'.fst'
  exact bool_and' (Measure.adjacent_poly.comp (v.prod (a.fst'.prod w)))
    (bool_and' (bool_not.comp (equalCity_poly.comp ((n.prod w).prod a.snd')))
      (bool_not.comp (listedIn_poly.comp ((n.prod p.snd').prod w))))

attribute [local irreducible] highDegree misses

theorem admits_poly :
    ComputableInPolyTime (fun p : Try × Cell => admits p.1 p.2)
      (encPair tryEnc nodeCode) encBool := by
  have p := fst tryEnc nodeCode
  have a := p.snd'
  have x := snd tryEnc nodeCode
  have g := p.fst'
  have r := g.fst'.fst'
  have n := r.fst'.fst'.fst'
  have k := g.snd'.fst'
  have passed := passes_poly.comp (r.prod (a.fst'.prod x))
  have ne := bool_not.comp (equalCity_poly.comp ((n.prod a.snd').prod x))
  have low := bool_not.comp (seesWith highDegree_poly id' k)
  have rem := avoids_poly.comp ((n.prod a.fst').prod k)
  have visited := Ribbon.access_poly.comp (((n.prod g.snd'.snd').prod rem).prod x)
  have apart := bool_not.comp (listedIn_poly.comp ((n.prod visited).prod a.snd'))
  have check := bool_not.comp (seesWith misses_poly (p.prod visited) k)
  exact bool_and' passed (bool_and' ne (bool_and' low (bool_and' apart check)))

attribute [local irreducible] admits

theorem aim_poly : ComputableInPolyTime aim tryEnc encBool := by
  have z := fst panelEnc sidesCode
  have a := snd panelEnc sidesCode
  exact bool_and' (ordinary_poly.comp (z.fst'.prod a.fst'))
    (bool_and' (passes_poly.comp (z.fst'.fst'.prod a))
      (seesWith admits_poly id' z.snd'.fst'))

attribute [local irreducible] aim

theorem fired_poly :
    ComputableInPolyTime (fun p : Panel × Row => fired p.1 p.2) callEnc encBool := by
  have z := fst panelEnc rowEnc
  have r := snd panelEnc rowEnc
  have a := r.fst'.fst'
  exact bool_and' r.snd'.fst'.fst' (bool_or' (aim_poly.comp (z.prod a))
    (aim_poly.comp (z.prod (a.snd'.prod a.fst'))))

theorem direction_poly :
    ComputableInPolyTime (fun p : Panel × Row => direction p.1 p.2) callEnc sidesCode := by
  have z := fst panelEnc rowEnc
  have a := (snd panelEnc rowEnc).fst'.fst'
  exact ComputableInPolyTime.ite (aim_poly.comp (z.prod a)) a (a.snd'.prod a.fst')

theorem links_poly : ComputableInPolyTime links rollEnc arcsEnc :=
  ComputableInPolyTime.map (id' (encIn:=rowEnc)).fst'.fst'

attribute [local irreducible] direction fired links

theorem tests_poly :
    ComputableInPolyTime (fun p : History × Cells × List Row => tests p.1 p.2.1 p.2.2)
      originEnc arcsEnc := by
  have h := fst historyCode (encPair nodesCode rollEnc)
  have r := snd historyCode (encPair nodesCode rollEnc)
  have z := h.prod (r.fst'.prod (links_poly.comp r.snd'))
  exact mapWith direction_poly z (filterWith fired_poly z r.snd')

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.tests_poly
