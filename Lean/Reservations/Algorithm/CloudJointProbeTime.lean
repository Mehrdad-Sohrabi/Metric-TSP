import CloudJointBoardTime
import CloudJointPathTests
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Cost of the changing-side test and all path comparisons -/
namespace Reservations.Paper.Cable.PathBoard
open Board Flex Market Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 580000
set_option maxRecDepth 9800

abbrev fieldCode := encPair encUnary (encPair linksCode (encPair linksCode nodeCode))
abbrev probeCode := encPair wireCode fieldCode
abbrev probesCode := encList probeCode
abbrev planPartsCode := encPair (encList stripCode) (encPair (encList itemCode) probesCode)
abbrev planCode := encPair linksCode planPartsCode
abbrev jobCode := encPair wiresCode probeCode
abbrev dataCode := encPair encUnary linksCode
abbrev tripCode := encPair dataCode linksCode
abbrev enabledCode := encPair wiresCode probesCode

section
attribute [local irreducible] encPair encNat encList encRat encUnary

theorem priorWire_poly :
    ComputableInPolyTime (fun q : Wire × Wire => priorWire q.1 q.2)
      (encPair wireCode wireCode) encBool := by
  have p := (fst wireCode wireCode).snd'
  have u := snd wireCode wireCode
  exact bool_and' (same_poly.comp (p.snd'.fst'.prod u))
    (binary_lt' u.snd'.fst' p.fst')

theorem beforeLinks_poly :
    ComputableInPolyTime (fun q : Wires × Probe => beforeLinks q.1 q.2)
      jobCode linksCode := by
  have p := snd wiresCode probeCode
  have rows := filterWith priorWire_poly p.fst' (fst wiresCode probeCode)
  have lists := (ComputableInPolyTime.map (snd faceCode infoCode).snd'.snd').comp rows
  have cables := (flatten indexCode).comp lists
  exact (listAppend indexCode).comp (p.snd'.snd'.fst'.prod cables)

theorem search_poly :
    ComputableInPolyTime (fun q : (ℕ × Rows) × ℕ => search q.1.1 q.1.2 q.2)
      (encPair dataCode encNat) nodeCode := by
  have g := fst dataCode encNat
  have y := snd dataCode encNat
  have tree := (vertices_poly.comp g.fst').prod g.snd'
  exact (layer_poly.comp (tree.prod (y.prod y))).of_enc_eq fun q => by
    simp [search, vertices]

theorem endpoint_poly :
    ComputableInPolyTime (fun q : (ℕ × Rows) × ℕ => endpoint q.1.1 q.1.2 q.2)
      (encPair dataCode encNat) encBool := by
  have g := fst dataCode encNat
  have w := snd dataCode encNat
  have p := fst (encPair linksCode encNat) encNat
  have hit := contains p.fst' (p.snd'.prod (snd (encPair linksCode encNat) encNat))
  have xs := filterWith hit (g.snd'.prod w) (binary_range.comp g.fst')
  exact bool_not.comp ((listIsEmpty' encNat).comp xs)

attribute [local irreducible] priorWire beforeLinks search endpoint

theorem reaches_poly :
    ComputableInPolyTime (fun q : ((ℕ × Rows) × Rows) × ℕ =>
      reaches q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair tripCode encNat) encBool := by
  have m := fst tripCode encNat
  have seen := search_poly.comp (m.fst'.prod (snd tripCode encNat))
  have p := fst (encPair nodeCode dataCode) encNat
  have w := snd (encPair nodeCode dataCode) encNat
  have hit := bool_and' (contains p.fst' w) (endpoint_poly.comp (p.snd'.prod w))
  have n := m.fst'.fst'
  have xs := filterWith hit (seen.prod (n.prod m.snd')) (binary_range.comp n)
  exact bool_not.comp ((listIsEmpty' encNat).comp xs)

theorem test_poly :
    ComputableInPolyTime (fun q : Wires × Probe => test q.1 q.2)
      jobCode encBool := by
  have p := (snd wiresCode probeCode).snd'
  have trip := (p.fst'.prod beforeLinks_poly).prod p.snd'.snd'.fst'
  have data := fst (encPair nodeCode tripCode) encNat
  have y := snd (encPair nodeCode tripCode) encNat
  have hit := bool_and' (contains data.fst' y) (reaches_poly.comp (data.snd'.prod y))
  have xs := filterWith hit (p.snd'.snd'.snd'.prod trip) (binary_range.comp p.fst')
  exact bool_not.comp ((listIsEmpty' encNat).comp xs)

attribute [local irreducible] reaches test

theorem ticket_poly :
    ComputableInPolyTime (fun q : Wires × Probe => ticket q.1 q.2)
      jobCode ticketCode := by
  have p := snd wiresCode probeCode
  have w := p.fst'.snd'
  have field := p.snd'.snd'
  have extra := (listAppend indexCode).comp (field.fst'.prod field.snd'.fst')
  exact w.fst'.prod (w.snd'.snd'.prod (ite' test_poly field.fst' extra))

theorem choice_poly :
    ComputableInPolyTime (fun q : Wires × Probe => choice q.1 q.2)
      jobCode faceCode := by
  have f := (snd wiresCode probeCode).fst'.fst'
  have s := f.snd'.snd'
  exact f.fst'.prod (f.snd'.fst'.prod (ite' test_poly (bool_not.comp s) s))

theorem panel_poly :
    ComputableInPolyTime (fun q : (Wires × Probes) × Strip => panel q.1.1 q.1.2 q.2)
      (encPair enabledCode stripCode) bandCode := by
  have a := fst enabledCode stripCode
  have r := snd enabledCode stripCode
  have hit := same_poly.comp ((fst encNat probeCode).prod (snd encNat probeCode).fst')
  have live := filterWith hit r.fst' a.snd'
  exact r.snd'.fst'.prod (r.snd'.snd'.prod (mapWith ticket_poly a.fst' live))

attribute [local irreducible] choice ticket panel

theorem dispatch_poly :
    ComputableInPolyTime (fun q : Plan × History => dispatch q.1 q.2)
      (encPair planCode historyCode) dispatchCode := by
  have b := fst planCode historyCode
  have s := snd planCode historyCode
  have ps := b.snd'.snd'.snd'
  have ws := (ComputableInPolyTime.map (fst wireCode fieldCode)).comp ps
  have on := filterWith enabled_poly s ws
  have live := enabled_poly.comp
    ((fst historyCode probeCode).prod (snd historyCode probeCode).fst')
  have selected := filterWith live s ps
  have bands := mapWith panel_poly (on.prod selected) b.snd'.fst'
  have commands := mapWith issue_poly on b.snd'.snd'.fst'
  exact b.fst'.prod (bands.prod (commands.prod (mapWith choice_poly on ps)))

theorem run_poly : ComputableInPolyTime run planCode answerCode :=
  runDispatch_poly ((length_list probeCode).comp
    (snd linksCode planPartsCode).snd'.snd') dispatch_poly

end
end Reservations.Paper.Cable.PathBoard
#print axioms Reservations.Paper.Cable.PathBoard.run_poly
