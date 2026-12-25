import CloudFlexStaticRecorded
import CloudKeepPrepared
import Shift.ShoreTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# From the incidence plan built by ShiftMachine to the global scheduled table
This file uses the deterministic equal-level order from PairOrder.
-/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex Flex.Measure SmallCut Keep ShiftMachine
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

abbrev SourceFile := (SweepRoot × ShiftMachine.Layout) × ShiftMachine.Table
abbrev sourceFileCode := encPair Keep.runEnc ShiftMachine.tableEnc

abbrev Manual := SweepRoot × ShiftMachine.Bundle
abbrev manualCode := encPair sweepRootEnc ShiftMachine.bundleEnc

def actual (a : Manual) : OldRows.Program :=
  bundle ((Keep.archive (a.1,a.2.1),ShiftMachine.indexed a.2.2.2.1),a.2.2.1)

def fromFile (f : SourceFile) := rows (Keep.archive f.1) (ShiftMachine.indexed f.2)

section
attribute [local irreducible] encPair encNat encRat encList encUnary encBool rows
attribute [local irreducible] Keep.archive ShiftMachine.indexed

theorem fromFile_poly : ComputableInPolyTime fromFile sourceFileCode sourcesCode :=
  rows_poly.comp ((Keep.archive_poly.comp (fst Keep.runEnc ShiftMachine.tableEnc)).prod
    (ShiftMachine.indexed_poly.comp (snd Keep.runEnc ShiftMachine.tableEnc)))

theorem actual_poly : ComputableInPolyTime actual manualCode programCode := by
  have a := fst sweepRootEnc ShiftMachine.bundleEnc
  have b := snd sweepRootEnc ShiftMachine.bundleEnc
  have z := Keep.archive_poly.comp (a.prod b.fst')
  have t := ShiftMachine.indexed_poly.comp b.snd'.snd'.fst'
  exact bundle_poly.comp ((z.prod t).prod b.snd'.fst')

end

noncomputable section
open scoped Classical
variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    {hx : IsHeldKarpFeasible (edgeVec (n+1) xs)}
    {b : ShiftMachine.Bundle}

theorem fromFile_spec (hc : Metric c) (hs : (s:ℝ) = d.u) (v : Built d hx b) :
    OldRows.Table v.Q
      (fromFile (((((input c,s),xs),(Fin.last n).val),b.1),b.2.2.1)) := by
  have ord : Ordered v.P := fun _ _ => v.P.city_rank
  have hk (E) : (∃ F ∈ Keep.removed b.1, SmallCut.members (n+1) F = E) ↔ E ∈ v.P.removals := by
    simp only [SmallCut.members_decode,removed_iff v.records]
  have event (a : ShiftMachine.Event) :
      Flex.Measure.extract (n+1) a = interpret (n+1) a.2.1 a.2.2 := by
    simp only [Flex.Measure.extract,interpret,ShiftMachine.family,funext (SmallCut.members_decode (n+1))]
  simp only [fromFile,Keep.archive,normalize_input,Prim.cities_correct]
  refine rows_spec ord (Keep.hierarchy_clusters hc hs) (Keep.prices_correct hc) rfl hk ?_
  obtain ⟨f,ok⟩ := enumerate_sites v.table
  exact ⟨f,fun j => ⟨(event _).trans (ok j).1.2,label_names (ok j).2.1,
    label_names (ok j).2.2.1,label_names (ok j).2.2.2⟩⟩

theorem actual_spec (hc : Metric c) (hs : (s:ℝ) = d.u) (v : Built d hx b) :
    Good v.Q (actual ((((input c,s),xs),(Fin.last n).val),b)) := by
  refine ⟨?_,Keep.prices_correct hc,rfl,copies_of_map v.tree,fromFile_spec hc hs v⟩
  simp only [actual,bundle,Keep.archive,normalize_input,Prim.cities_correct]

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.fromFile_spec
#print axioms Reservations.Paper.Cable.OldRows.fromFile_poly

#print axioms Reservations.Paper.Cable.OldRows.actual_spec
#print axioms Reservations.Paper.Cable.OldRows.actual_poly
