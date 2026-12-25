import CloudFlexRoute
import CloudFlexPoleTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Polynomial-time assembly of the tables from rational edge portions
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1600000

abbrev partCode := encPair encNat (encPair encNat encRat)
abbrev partsCode := encList partCode
abbrev routeCode := encPair sidesCode (encPair nodesCode partsCode)
abbrev routesCode := encList routeCode
abbrev sourceCode := encPair (encPair encUnary encNat) nodeCode
abbrev prepareCode := encPair (encPair sourceCode routesCode) (encPair treeCode nodesCode)
abbrev sourcePart := (ℕ × Cell) × Part
abbrev sourcePartCode := encPair (encPair encNat nodeCode) partCode

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem deposit_poly :
    ComputableInPolyTime (fun p : sourcePart => deposit p.1.1 p.1.2 p.2)
      sourcePartCode rowCode := by
  have hp := fst (encPair encNat nodeCode) partCode
  have hv := snd (encPair encNat nodeCode) partCode
  have hi := hv.fst'
  have hj := hv.snd'.fst'
  have hq := hv.snd'.snd'
  have hr := bool_or' (hi.beq hp.fst') (hj.beq hp.fst')
  have hleft := ((cons encNat).comp (hi.prod (const []))).prod hq
  have hright := ((cons encNat).comp (hj.prod (const []))).prod hq
  have h0 : ComputableInPolyTime (fun _ : sourcePart => (([] : Cell),(0:ℚ)))
      sourcePartCode rowCode := const _
  exact ComputableInPolyTime.ite hr h0 (ComputableInPolyTime.ite (contains hp.snd' hj) hleft
    (ComputableInPolyTime.ite (contains hp.snd' hi) hright h0))

attribute [local irreducible] deposit

theorem toSignal_poly :
    ComputableInPolyTime (fun p : ℕ × Route => toSignal p.1 p.2)
      (encPair encNat routeCode) (encPair sidesCode (encList rowCode)) := by
  have hr := fst encNat routeCode
  have hq := snd encNat routeCode
  exact hq.fst'.prod (mapWith deposit_poly (hr.prod hq.fst'.snd') hq.snd'.snd')

theorem atWall_poly :
    ComputableInPolyTime (fun p : (ℕ × Cell) × Route => atWall p.1.1 p.1.2 p.2)
      (encPair inclusionCode routeCode) encBool := by
  have hp := fst inclusionCode routeCode
  have hq := snd inclusionCode routeCode
  have h := filterWith equalCity_poly hp hq.snd'.fst'
  exact bool_not.comp ((listIsEmpty' nodeCode).comp h)

attribute [local irreducible] toSignal atWall

theorem signals_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × Cell) × List Route => signals p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair sourceCode routesCode) signalsCode := by
  have hp := fst sourceCode routesCode
  have hq := snd sourceCode routesCode
  have h := filterWith atWall_poly (hp.fst'.fst'.prod hp.snd') hq
  exact mapWith toSignal_poly hp.fst'.snd' h

attribute [local irreducible] signals

theorem prepare_poly :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × Cell) × List Route) × Tree × Cells =>
        prepare p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      prepareCode (encList dataCode) := by
  have hp := fst (encPair sourceCode routesCode) (encPair treeCode nodesCode)
  have hx := snd (encPair sourceCode routesCode) (encPair treeCode nodesCode)
  have hctx := (hp.fst'.fst'.fst'.prod hx.fst').prod hx.snd'
  exact bundle_poly.comp (hctx.prod (signals_poly.comp hp))
end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.prepare_poly
