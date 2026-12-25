import CloudExteriorDelivery
import CloudExteriorSweepTime
import CloudExteriorChooseTwoTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! End-to-end polynomial-time generation of the sixteen requests. -/
noncomputable section
namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1620000
set_option maxRecDepth 9300

attribute [local irreducible] encBool encUnary encNat encRat encPair encList encBits
  sweep revised submitAll decode script twins
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {costs : α → List ℚ}
  {book : α → List Pair} {A : α → List Bundle} {counter : Counter}

theorem charge_time :
    ComputableInPolyTime (fun p : (ℕ × List Pair) × List ActionRow => charge p.1.1 p.1.2 p.2)
      (encPair labCode scriptEnc) jobCode := by
  have p := fst labCode scriptEnc
  have r := snd labCode scriptEnc
  exact (binList_time.comp (revised_time p.snd' r)).prod
    (submitAll_time (unary_add' p.fst' (const 1)) r)

theorem scripts_time (nine : Bool) (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hl : ComputableInPolyTime book src bookEnc)
    (ha : ComputableInPolyTime A src (encList bundleEnc)) :
    ComputableInPolyTime (fun w => scripts (n w) (costs w) (book w) (A w) nine)
      src (encList scriptEnc) := by
  have j := fst src positionEnc
  have f := script_time (hn.comp j) (hc.comp j) (hl.comp j) (snd src positionEnc) (ha.comp j)
  have first := mapWith f id' (const (Finset.univ : Finset Position).toList)
  have h := twins_time hn hc hl ha
  have last := (cons scriptEnc).comp
    (h.fst'.prod ((cons scriptEnc).comp (h.snd'.prod (const []))))
  exact (listAppend scriptEnc).comp
    (first.prod (ite' (encC:=encBool) (const nine) last (const [])))

attribute [local irreducible] charge scripts
theorem invoices_time (time : ComputableInPolyTime counter counterEnc encIntBin) (nine : Bool) :
    ComputableInPolyTime (fun p : Single × List Bool => invoices counter nine p.1 p.2)
      sweepEnc (encList jobCode) := by
  have g := fst singleEnc encBits
  have n := g.fst'.fst'
  have l := decode_time.comp (n.prod (snd singleEnc encBits))
  exact mapWith charge_time (n.prod l) (scripts_time nine n g.snd'.fst' l (sweep_time time nine))

theorem demands_time (time : ComputableInPolyTime counter counterEnc encIntBin) :
    ComputableInPolyTime (fun p : Single × List Bool => demands counter p.1 p.2)
      sweepEnc (encList jobCode) :=
  (listAppend jobCode).comp ((invoices_time time true).prod (invoices_time time false))

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.demands_time
