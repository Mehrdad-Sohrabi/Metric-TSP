import CloudExteriorRepair
import CloudExteriorIssueTime
import CloudJointProgramTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial running time of the forest extension on arbitrary
input. Empty vertex records force exactly the requested number of
passes, even for invalid labels or empty cuts. -/
namespace Reservations.Exterior.Code
open Paper.SmallCut Paper.Flex Paper.Cable Paper.Proposals Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000
set_option maxRecDepth 8700
attribute [local irreducible] encList encPair encRat encNat encUnary encBool
  Paper.Cable.select canonical inside entry

theorem twin_time : ComputableInPolyTime twin bookEnc linksCode := by
  have sw := (snd encNat encNat).prod (fst encNat encNat)
  exact (listAppend indexCode).comp (binList_time.prod ((ComputableInPolyTime.map sw).comp binList_time))

attribute [local irreducible] twin
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {A : α → Cell} {O M : α → List Pair}
  {cs : α → List ℚ} {s : α → ℚ}

theorem patch_time (hn : ComputableInPolyTime n src encUnary)
    (ho : ComputableInPolyTime O src bookEnc) (hm : ComputableInPolyTime M src bookEnc) :
    ComputableInPolyTime (fun i => patch (n i) (O i) (M i)) src bookEnc := by
  have empty : ComputableInPolyTime (fun _ : ℕ => ([] : Cell)) encUnary nodeCode := const []
  have old := twin_time.comp ho
  have work := (listAppend indexCode).comp (old.prod (twin_time.comp hm))
  have scan := canonical_poly.comp (hn.prod old)
  have job := (((ComputableInPolyTime.map empty).comp (range.comp hn)).prod work).prod
    ((cons linksCode).comp (scan.prod (const [])))
  have tree := select_poly.comp job
  have u := fst src pairEnc
  have e := bin_time.comp (snd src pairEnc)
  have test := bool_and' (contains (tree.comp u) e) (bool_not.comp (contains (old.comp u) e))
  exact filterWith test id' (pairs_poly.comp hn)

attribute [local irreducible] patch
theorem sideRepair_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime cs src (encList encRat))
    (ha : ComputableInPolyTime A src nodeCode) (hs : ComputableInPolyTime s src encRat)
    (hl : ComputableInPolyTime O src bookEnc) :
    ComputableInPolyTime (fun i => sideRepair (n i) (cs i) (A i) (s i) (O i)) src bookEnc := by
  have m := unary_add' hn (const 1)
  have all := pairs_poly.comp m
  have j := fst src pairEnc
  have e := snd src pairEnc
  have dest := inside_time (ha.comp j) e
  have old := bool_and' dest (contains (hl.comp j) e)
  have cheap := bool_and' dest (rat_le' (entry_time (hn.comp j) (hc.comp j) e) (hs.comp j))
  exact patch_time m (filterWith old id' all) (filterWith cheap id' all)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.sideRepair_time
