import CloudKeepMarket
import CloudKeepQuoteTime
import CloudFlexBProgramTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Bit complexity of the weighted scan and the selected label list -/
namespace Reservations.Paper.Basis.ScanPrice
open Flex Flex.Measure Cable Attach Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 9800

abbrev tenderCode := encPair historyCode ledgerCode
abbrev marketEnc := encPair tenderCode rowsOfSides
abbrev orderCode := encPair tenderCode indexCode
abbrev rowEnc := encPair (encPair sidesCode positionCode)
  (encPair (encPair encBool encBool) encRat)

section
attribute [local irreducible] encNat encRat encUnary encList encPair Measure.pair
attribute [local irreducible] heavy inside ordinary arc vertices graph core pool
attribute [local irreducible] localLink layer buy capped mean indices Attach.run

theorem both_poly : ComputableInPolyTime both rowsOfSides rowsOfSides := by
  have p := snd encBool sidesCode
  have rev := mapWith (p.snd'.prod p.fst') (const true) (id' (encIn:=rowsOfSides))
  exact (listAppend sidesCode).comp (id'.prod rev)

theorem locked_poly :
    ComputableInPolyTime (fun p : Market => locked p.1.1 p.2) marketEnc linksCode := by
  have p := (fst tenderCode rowsOfSides).fst'
  have h := (p.fst'.fst'.fst'.fst'.prod (vertices_poly.comp p)).prod
    (both_poly.comp (snd tenderCode rowsOfSides))
  exact filterWith localLink_poly h (core_poly.comp p)

theorem bridge_poly :
    ComputableInPolyTime (fun p : History × Index => bridge p.1 p.2) qiCode encBool := by
  have H := fst historyCode indexCode
  have e := snd historyCode indexCode
  have g := (vertices_poly.comp H).prod (graph_poly.comp H)
  have b := bool_not.comp (contains (layer_poly.comp (g.prod e)) e.snd')
  have w := pair_poly.comp (H.fst'.fst'.fst'.prod arc_poly)
  exact bool_and' b (rat_le' (const Column.h) w)

theorem licensed_poly :
    ComputableInPolyTime (fun p : History × Index => licensed p.1 p.2) qiCode encBool := by
  have H := fst historyCode indexCode
  have h := heavy_poly.comp (H.prod arc_poly)
  have u := ordinary_poly.comp (H.prod arc_poly.fst')
  have v := ordinary_poly.comp (H.prod arc_poly.snd')
  exact bool_and' (bool_not.comp h) (bool_and' u v)

attribute [local irreducible] bridge licensed

theorem offered_poly :
    ComputableInPolyTime (fun p : Tender × Index => offered p.1 p.2) orderCode lotCode := by
  have Z := fst tenderCode indexCode
  have e := Z.fst'.prod (snd tenderCode indexCode)
  exact (Z.fst'.fst'.fst'.prod (arc_poly.comp e)).prod (Z.snd'.prod (licensed_poly.comp e))

attribute [local irreducible] offered

theorem discount_poly :
    ComputableInPolyTime (fun p : Tender × Index => discount p.1 p.2) orderCode encRat := by
  have e := (fst tenderCode indexCode).fst'.prod (snd tenderCode indexCode)
  exact ComputableInPolyTime.ite (bridge_poly.comp e) (const 0) (capped_poly.comp offered_poly)

attribute [local irreducible] discount

theorem cost_poly :
    ComputableInPolyTime (fun p : Tender × Index => cost p.1 p.2) orderCode encRat := by
  have H := (fst tenderCode indexCode).fst'
  have e := H.prod (snd tenderCode indexCode)
  have a := H.prod (arc_poly.comp e)
  have avg := rat_sub' (const 0) (mean_poly.comp offered_poly.fst')
  have u := ComputableInPolyTime.ite (inside_poly.comp a) (const 1) avg
  exact ComputableInPolyTime.ite (heavy_poly.comp a) u (rat_sub' (const 0) discount_poly)

attribute [local irreducible] cost

theorem levels_poly {I G : Market → Rows} (hi : ComputableInPolyTime I marketEnc linksCode)
    (hg : ComputableInPolyTime G marketEnc linksCode) :
    ComputableInPolyTime (fun z => band (cost z.1) (graph z.1.1) (I z) (G z)) marketEnc stageCode := by
  have k := fst (encPair marketEnc indexCode) indexCode
  have Z := k.fst'.fst'
  have cmp := rat_le' (cost_poly.comp (Z.prod k.snd'))
    (cost_poly.comp (Z.prod (snd (encPair marketEnc indexCode) indexCode)))
  have h := fst marketEnc indexCode
  have next := filterWith cmp id' (hg.comp h)
  have level := (listAppend indexCode).comp ((hi.comp h).prod next)
  have steps := graph_poly.comp (fst tenderCode rowsOfSides).fst'
  exact (cons linksCode).comp (hi.prod (mapWith level id' steps))

theorem bid_poly : ComputableInPolyTime bid marketEnc packetCode := by
  have H := (fst tenderCode rowsOfSides).fst'
  have g := graph_poly.comp H
  have p := pool_poly.comp H
  have lo := levels_poly locked_poly p
  have hi := levels_poly p g
  have stages := (listAppend linksCode).comp (lo.prod hi)
  exact ((vertices_poly.comp H).prod g).prod ((const []).prod stages)

attribute [local irreducible] bid

theorem selected_poly : ComputableInPolyTime selected marketEnc linksCode :=
  filterWith (increasing_poly.comp (snd encBool indexCode))
    (const true) (Attach.run_poly.comp bid_poly)

theorem file_poly :
    ComputableInPolyTime (fun p : Tender × Index => file p.1 p.2) orderCode rowEnc := by
  have H := (fst tenderCode indexCode).fst'
  have e := H.prod (snd tenderCode indexCode)
  have a := arc_poly.comp e
  have h := heavy_poly.comp (H.prod a)
  have b := bridge_poly.comp e
  have pick := buy_poly.comp (offered_poly.prod (bool_or' h b))
  exact (a.prod pick).prod ((h.prod b).prod (ComputableInPolyTime.ite h (const 0) discount_poly))

theorem emit_poly : ComputableInPolyTime emit marketEnc (encList rowEnc) :=
  mapWith file_poly (fst tenderCode rowsOfSides) selected_poly

end
end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.emit_poly
