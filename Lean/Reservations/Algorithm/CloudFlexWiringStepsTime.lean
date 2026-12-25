import CloudFlexWiringSteps
import CloudFlexWiringJobTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary time bounds for the full removal log scan -/
namespace Reservations.Paper.Attach
open Flex Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

abbrev entryCode := encPair nodeCode (encPair nodeCode linksCode)
abbrev entriesCode := encList entryCode
abbrev inputCode := encPair treeCode (encPair linksCode entriesCode)
abbrev rowCode := encPair linksCode entryCode

section
attribute [local irreducible] encUnary encNat encPair encList

theorem within_poly : ComputableInPolyTime (fun p : Cell × Index => within p.1 p.2)
    (encPair nodeCode indexCode) encBool := by
  have hu := fst nodeCode indexCode
  have hv := snd nodeCode indexCode
  exact bool_and' (contains hu hv.fst') (contains hu hv.snd')

theorem single_poly : ComputableInPolyTime single linksCode encBool := by
  have h := snd indexCode indexCode
  have ht := h.bne (fst indexCode indexCode)
  have hl : ComputableInPolyTime (fun l : Rows => l) linksCode linksCode := id'
  have hh := listHeadDWithInput hl (const (0,0))
  exact (listIsEmpty' indexCode).comp (filterWith ht hh hl)

attribute [local irreducible] within single

theorem residual_poly : ComputableInPolyTime (fun p : Rows × Entry => residual p.1 p.2)
    rowCode linksCode :=
  filterWith within_poly (snd linksCode entryCode).fst' (fst linksCode entryCode)

theorem extraStage_poly : ComputableInPolyTime (fun p : Rows × Entry => extraStage p.1 p.2)
    rowCode linksCode := by
  have hm := filterWith within_poly (snd linksCode entryCode).snd'.fst' (fst linksCode entryCode)
  exact (listAppend indexCode).comp (residual_poly.prod hm)

attribute [local irreducible] residual extraStage

theorem levelsAt_poly : ComputableInPolyTime (fun p : Rows × Entry => levelsAt p.1 p.2)
    rowCode stageCode := by
  have h := single_poly.comp (snd linksCode entryCode).snd'.snd'
  have hl := (cons linksCode).comp (extraStage_poly.prod (const []))
  exact (cons linksCode).comp (residual_poly.prod (ite' h hl (const [])))

theorem both_poly : ComputableInPolyTime both entryCode linksCode := by
  have hs := (snd nodeCode (encPair nodeCode linksCode)).snd'
  have sw := (snd encNat encNat).prod (fst encNat encNat)
  exact (listAppend indexCode).comp (hs.prod ((ComputableInPolyTime.map sw).comp hs))

attribute [local irreducible] levelsAt both run

theorem packet_poly : ComputableInPolyTime packet inputCode packetCode := by
  have hp := fst treeCode (encPair linksCode entriesCode)
  have hd := snd treeCode (encPair linksCode entriesCode)
  have req := (flatten indexCode).comp ((ComputableInPolyTime.map both_poly).comp hd.snd')
  have whole := (listAppend indexCode).comp (hd.fst'.prod req)
  have stages := flatMapWith levelsAt_poly hp.snd' hd.snd'
  exact hp.prod (whole.prod stages)

theorem connect_poly : ComputableInPolyTime connect inputCode linksCode :=
  run_poly.comp packet_poly

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.connect_poly
