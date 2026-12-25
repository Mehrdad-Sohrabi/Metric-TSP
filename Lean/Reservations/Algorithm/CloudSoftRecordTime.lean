import CloudSoftRecord
import CloudSoftListTime
import CloudKeepAimTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Complexity of the one-chord exclusion rule -/
namespace Reservations.Paper.Ribbon
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Flex.Measure
open Paper.Basis Paper.Basis.ScanPrice
set_option maxHeartbeats 610000
set_option maxRecDepth 10200

abbrev itemCode := encPair nodeCode sidesCode
abbrev itemsCode := encList itemCode
attribute [local irreducible] Measure.adjacent encBool encNat encRat encUnary encList encPair equalCity listedIn path
variable {α : Type} {src : α ↪ List Bool} {t : α → Trail}
    {a u : α → Item} {W : α → Cell} {K F C : α → Cells} {v : α → Rate}
    {L : α → List Item}

theorem difference_time :
    ComputableInPolyTime (fun x : Arc × ℕ => difference x.1.1 x.1.2 x.2)
      (encPair sidesCode encUnary) encBool := by
  have p := fst sidesCode encUnary
  have i := unary_to_binary.comp (snd sidesCode encUnary)
  exact bool_not.comp (beq (contains p.fst' i) (contains p.snd' i))

attribute [local irreducible] difference sees
theorem tie_time {n : α → ℕ} {x y : α → Cell}
    (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime x src nodeCode) (hy : ComputableInPolyTime y src nodeCode) :
    ComputableInPolyTime (fun z => tie (n z) (x z) (y z)) src encBool := by
  have p := fst sidesCode encUnary
  have i := snd sidesCode encUnary
  unfold tie
  have j := unary_to_binary.comp i
  have prev := seesWith difference_time p (ComputableInPolyTime.range.comp i)
  have test := bool_and' (contains p.snd' j)
    (bool_and' (bool_not.comp (contains p.fst' j)) (bool_not.comp prev))
  exact seesWith test (hx.prod hy) (ComputableInPolyTime.range.comp hn)

theorem target_time (hv : ComputableInPolyTime v src rateCode)
    (ha : ComputableInPolyTime a src itemCode) (hw : ComputableInPolyTime W src nodeCode) :
    ComputableInPolyTime (fun z => target (v z) (a z) (W z)) src encBool := by
  unfold target
  exact bool_and' (Measure.adjacent_poly.comp (hv.prod (ha.fst'.prod hw)))
    (bool_not.comp (equalCity_poly.comp ((hv.fst'.fst'.prod hw).prod ha.snd'.fst')))

attribute [local irreducible] tie target
theorem insidePath_time (hv : ComputableInPolyTime v src rateCode)
    (ht : ComputableInPolyTime t src trailCode) (ha : ComputableInPolyTime a src itemCode)
    (hw : ComputableInPolyTime W src nodeCode) :
    ComputableInPolyTime (fun z => insidePath (v z) (t z) (a z) (W z)) src encBool := by
  have p := fst src nodeCode
  have x := snd src nodeCode
  have aa := ha.comp p
  have test := bool_and' (target_time (hv.comp p) aa x)
    (path_time (ht.comp p) aa.fst' (hw.comp p) x)
  exact bool_not.comp (seesWith test id' ht.snd')

attribute [local irreducible] insidePath
theorem owner_time (hv : ComputableInPolyTime v src rateCode)
    (ht : ComputableInPolyTime t src trailCode) (ha : ComputableInPolyTime a src itemCode)
    (hu : ComputableInPolyTime u src itemCode) :
    ComputableInPolyTime (fun z => owner (v z) (t z) (a z) (u z)) src encBool :=
  bool_and' (target_time hv ha hu.fst') (bool_and' (insidePath_time hv ht ha hu.fst')
    (bool_or' (bool_not.comp (insidePath_time hv ht hu ha.fst'))
      (tie_time hv.fst'.fst' ha.fst' hu.fst')))

attribute [local irreducible] owner
theorem omitted_time (hv : ComputableInPolyTime v src rateCode)
    (ht : ComputableInPolyTime t src trailCode) (hl : ComputableInPolyTime L src itemsCode)
    (ha : ComputableInPolyTime a src itemCode) :
    ComputableInPolyTime (fun z => omitted (v z) (t z) (L z) (a z)) src nodesCode := by
  have p := fst src itemCode
  have test := owner_time (hv.comp p) (ht.comp p) (ha.comp p) (snd src itemCode)
  exact (ComputableInPolyTime.map (fst nodeCode sidesCode)).comp (filterWith test id' hl)

theorem useLabels_time (hv : ComputableInPolyTime v src rateCode)
    (hk : ComputableInPolyTime K src nodesCode) (hf : ComputableInPolyTime F src nodesCode)
    (ha : ComputableInPolyTime a src itemCode) (hc : ComputableInPolyTime C src nodesCode) :
    ComputableInPolyTime (fun z => useLabels (v z) (K z) (F z) (a z) (C z)) src nodesCode := by
  have p := fst src nodeCode
  have x := snd src nodeCode
  have n := (hv.comp p).fst'.fst'
  have test := bool_and' (target_time (hv.comp p) (ha.comp p) x)
    (bool_and' (bool_not.comp (listedIn_poly.comp ((n.prod (hf.comp p)).prod x)))
      (bool_not.comp (listedIn_poly.comp ((n.prod (hc.comp p)).prod x))))
  exact filterWith test id' hk

theorem selectedLabels_time (hv : ComputableInPolyTime v src rateCode)
    (ht : ComputableInPolyTime t src trailCode) (hf : ComputableInPolyTime F src nodesCode)
    (hl : ComputableInPolyTime L src itemsCode) (ha : ComputableInPolyTime a src itemCode) :
    ComputableInPolyTime (fun z => selectedLabels (v z) (t z) (F z) (L z) (a z)) src nodesCode :=
  useLabels_time hv ht.snd' hf ha (omitted_time hv ht hl ha)

end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.selectedLabels_time
