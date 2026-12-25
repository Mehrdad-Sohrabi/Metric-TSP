import CloudWallEntry
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time bound for the full table of charged contacts. -/
namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Cable.OldRows Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000
set_option maxRecDepth 10800

abbrev trialCode := encPair OldRows.programCode encRat
abbrev atRowCode := encPair trialCode sampleCode
abbrev formCode := encPair atRowCode nodeCode
abbrev entryCode := encPair (encPair Mate.contactCode (encPair encRat encNat))
  (encPair (encPair nodeCode nodeCode) (encPair linksCode (encPair encBool encRat)))
abbrev tableCode := encList entryCode

section
attribute [local irreducible] encPair encList encNat encUnary encRat encBool
attribute [local irreducible] OldRows.sequence arranged distinctCells charged selected
attribute [local irreducible] pioneer greater ask OldRows.lower PathBoard.span largePart limit points

theorem fee_poly : ComputableInPolyTime (fun p : ℚ × ℚ => fee p.1 p.2)
    (encPair encRat encRat) encRat := by
  have z := rat_div' (snd encRat encRat) (fst encRat encRat)
  exact rat_div' (maxPoly (const 0) (rat_sub' (rat_sub' z (const 1)) (const Column.u)))
    (const (1+Column.u))

theorem cityMin_poly : ComputableInPolyTime (fun p : ℕ × Cell => cityMin p.1 p.2)
    (encPair encUnary nodeCode) encNat :=
  listGetD_binary (encA:=encNat) 0 points_poly (const 0)

theorem atRow_poly : ComputableInPolyTime (fun p : Trial × Sample => atRow p.1 p.2)
    atRowCode evaluationCode := by
  have q := id' (encIn:=atRowCode)
  exact listGetD_binary (encA:=evaluationCode) default
    (arranged_poly.comp q.fst'.fst'.snd') q.snd'.fst'.fst'.fst'

attribute [local irreducible] atRow fee cityMin

theorem actual_poly : ComputableInPolyTime (fun p : Trial × Sample => actual p.1 p.2)
    atRowCode nodesCode := by
  have q := id' (encIn:=atRowCode)
  have prog := q.fst'.fst'
  have g := arranged_poly.comp prog.snd'
  have ch := charged_poly.comp (g.prod atRow_poly)
  exact ite' (selected_poly.comp atRow_poly)
    (distinctCells_poly.comp (prog.fst'.fst'.fst'.prod ch)) (const [])

theorem form_poly : ComputableInPolyTime
    (fun p : (Trial × Sample) × Cell => form p.1.1 p.1.2 p.2) formCode entryCode := by
  have q := id' (encIn:=formCode)
  have b := q.fst'.fst'
  have v := b.fst'.fst'.fst'
  have s := q.fst'.snd'
  have g := atRow_poly.comp q.fst'
  have l := g.fst'.snd'
  have U := q.snd'
  have p := pioneer_poly.comp (v.prod (U.prod (greater_poly.comp g)))
  have a := ask_poly.comp (v.prod p)
  have t := limit_poly.comp (l.prod b.snd')
  have G := OldRows.lower_poly.comp (((v.prod (OldRows.sequence_poly.comp b.fst'.snd')).prod s).prod t)
  have label := l.prod (s.fst'.fst'.fst'.prod p)
  have byOrder := (fee_poly.comp (l.prod a)).prod (cityMin_poly.comp (v.fst'.prod U))
  have area := U.prod (PathBoard.span_poly.comp ((v.fst'.prod G).prod U))
  have due := (rat_lt' a t).prod (largePart_poly.comp (g.prod U))
  exact (label.prod byOrder).prod (area.prod (G.prod due))

attribute [local irreducible] form actual

theorem entries_poly : ComputableInPolyTime entries trialCode tableCode :=
  flatMapWith (mapWith form_poly id' actual_poly) id'
    (OldRows.sequence_poly.comp (fst OldRows.programCode encRat).snd')
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.entries_poly
