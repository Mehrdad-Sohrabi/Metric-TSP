import CloudFlexCashKit
import CloudKeepMarketTime
import CloudKeepCreditTime
import CloudBlockStreamTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary polynomial-time bound on the tracked tree and its ticket -/
namespace Reservations.Paper.Basis.ScanPrice.Cash
open Flex Flex.Measure Cable Attach Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1950000
set_option maxRecDepth 11000

abbrev lineCode := encPair sidesCode (encPair positionCode encRat)
abbrev outputCode := encPair encRat Basis.slipCode
abbrev queryCode := encPair tenderCode nodesCode
abbrev targetCode := encPair encUnary nodesCode

section
attribute [local irreducible] encList encPair encRat encUnary encNat encBool vertices
attribute [local irreducible] winner first retained offered arc graph Attach.run listedIn

theorem fee_poly :
    ComputableInPolyTime (fun p : Lot × Index => fee p.1 p.2) lotInput encRat := by
  have x := fst lotCode positionCode
  have c := first_poly.comp (x.fst'.prod (snd lotCode positionCode))
  exact rat_add' c (rat_mul' x.fst'.fst'.snd' retained_poly)

attribute [local irreducible] fee

theorem choice_poly : ComputableInPolyTime choice lotCode positionCode :=
  winner_poly (fst arcCode (encPair ledgerCode encBool)) fee_poly

theorem value_poly : ComputableInPolyTime value lotCode encRat :=
  fee_poly.comp (id'.prod choice_poly)

attribute [local irreducible] choice value

theorem key_poly :
    ComputableInPolyTime (fun p : Tender × Index => key p.1 p.2) orderCode encRat :=
  rat_sub' (const 0) (value_poly.comp offered_poly)

theorem line_poly :
    ComputableInPolyTime (fun p : Tender × Index => line p.1 p.2) orderCode lineCode := by
  have e := (fst tenderCode indexCode).fst'.prod (snd tenderCode indexCode)
  exact (arc_poly.comp e).prod ((choice_poly.comp offered_poly).prod (value_poly.comp offered_poly))

attribute [local irreducible] key line

theorem levels_poly {G : Tender → Rows} (hg : ComputableInPolyTime G tenderCode linksCode) :
    ComputableInPolyTime (fun z => band (key z) (graph z.1) [] (G z))
      tenderCode stageCode := by
  have k := fst orderCode indexCode
  have cmp := rat_le' (key_poly.comp k)
    (key_poly.comp (k.fst'.prod (snd orderCode indexCode)))
  have h := fst tenderCode indexCode
  have next := filterWith cmp id' (hg.comp h)
  have level := (listAppend indexCode).comp ((const []).prod next)
  have steps := graph_poly.comp (fst Flex.Measure.historyCode ledgerCode)
  exact (cons linksCode).comp ((const []).prod (mapWith level id' steps))

theorem job_poly : ComputableInPolyTime job tenderCode packetCode := by
  have H := fst Flex.Measure.historyCode ledgerCode
  have g := graph_poly.comp H
  have stages := (listAppend linksCode).comp ((Cash.levels_poly (G:=fun _ => []) (const [])).prod
    (Cash.levels_poly g))
  exact ((vertices_poly.comp H).prod g).prod ((const []).prod stages)

attribute [local irreducible] job

theorem picked_poly : ComputableInPolyTime picked tenderCode linksCode :=
  filterWith (increasing_poly.comp (snd encBool indexCode))
    (const true) (Attach.run_poly.comp job_poly)

theorem printTree_poly : ComputableInPolyTime printTree tenderCode (encList lineCode) :=
  mapWith line_poly id' picked_poly

theorem insideBlock_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Line => insideBlock p.1.1 p.1.2 p.2)
      (encPair targetCode lineCode) encBool := by
  have K := fst targetCode lineCode
  have r := (snd targetCode lineCode).fst'
  exact bool_and' (listedIn_poly.comp (K.prod r.fst')) (listedIn_poly.comp (K.prod r.snd'))

attribute [local irreducible] printTree insideBlock

theorem issue_poly :
    ComputableInPolyTime (fun p : Tender × Cells => issue p.1 p.2) queryCode outputCode := by
  have z := fst tenderCode nodesCode
  have K := z.fst'.fst'.fst'.fst'.fst'.prod (snd tenderCode nodesCode)
  have u := filterWith insideBlock_poly K (printTree_poly.comp z)
  have v := (snd encBool lineCode).snd'
  have price := rationalSum_poly.comp (mapWith v.snd' (const true) u)
  have pair := (unary_to_binary.comp v.fst'.fst').prod (unary_to_binary.comp v.fst'.snd')
  have labels := mapWith pair (const true) u
  exact price.prod (labels.prod (const []))

end
end Reservations.Paper.Basis.ScanPrice.Cash
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.issue_poly

