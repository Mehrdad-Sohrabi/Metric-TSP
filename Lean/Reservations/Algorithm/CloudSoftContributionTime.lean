import CloudSoftPoolTime
import CloudSoftContribution
import CloudJointSoftEdgesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for all unary and pairwise physical prices -/
namespace Reservations.Paper.Ribbon
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Flex.Measure
open Paper.Basis Paper.Basis.ScanPrice
set_option maxHeartbeats 650000
set_option maxRecDepth 10200

attribute [local irreducible] encBool encNat encRat encUnary encList encPair equalCity listedIn path
variable {α : Type} {src : α ↪ List Bool} {t : α → Trail}
    {a u : α → Item} {W : α → Cell} {K F C : α → Cells} {v : α → Rate}
    {L : α → List Item}

variable {p : α → History} {r : α → Sections.Panel} {U V : α → Cell}
    {mask : α → Cells} {es : α → Cable.Rows} {w : α → ℚ}
    {z : α → Tender} {T : α → List Row}

attribute [local irreducible] Desk.pairTest Cash.keep Desk.backup Cash.baseFee
  useLabels assessment surcharge owner Sections.links

theorem predecessor_time (hz : ComputableInPolyTime z src tenderCode)
    (ht : ComputableInPolyTime T src (encList rowEnc)) (ha : ComputableInPolyTime a src itemCode) :
    ComputableInPolyTime (fun i => predecessor (z i) (T i) (a i)) src encRat := by
  have p := fst src rowEnc
  have n := hz.fst'.fst'.fst'.fst'.fst'
  have e := ha.fst'.prod ha.snd'.snd'
  have hit := filterWith (Desk.pairTest_time (n.comp p) (e.comp p) (snd src rowEnc)) id' ht
  exact (Cash.keep_poly.comp (hz.prod hit)).snd'

attribute [local irreducible] predecessor
theorem contribution_time (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (hf : ComputableInPolyTime F src nodesCode) (ha : ComputableInPolyTime a src itemCode)
    (hc : ComputableInPolyTime C src nodesCode) :
    ComputableInPolyTime (fun i => contribution (z i) (K i) (T i) (F i) (a i) (C i)) src encRat := by
  have v := hz.fst'.fst'.fst'
  have allowed := useLabels_time v hk hf ha hc
  have backup := Desk.backup_time hz ha.fst' allowed
  have bill := Cash.baseFee_poly.comp (hz.prod backup)
  have value := assessment_time hz.fst' ha.fst' ha.snd'.fst'
  have hit := surcharge_time v hf ha.fst'
  have further := surcharge_time v hc ha.fst'
  have factor := rat_add' (rat_add' (rat_sub' (const 1) value) hit) further
  exact rat_sub' (predecessor_time hz ht ha) (rat_mul' bill factor)

attribute [local irreducible] contribution
theorem marginal_time (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (hf : ComputableInPolyTime F src nodesCode) (ha : ComputableInPolyTime a src itemCode)
    (hu : ComputableInPolyTime u src itemCode) :
    ComputableInPolyTime (fun i => marginal (z i) (K i) (T i) (F i) (a i) (u i)) src encRat := by
  have v := hz.fst'.fst'.fst'
  have n := v.fst'.fst'
  have t := (n.prod (Sections.links_poly.comp ht)).prod hk
  have same := equalCity_poly.comp ((n.prod ha.fst').prod hu.fst')
  have r := owner_time v t ha hu
  have base := contribution_time hz hk ht hf ha (const [])
  have skip := (cons nodeCode).comp (hu.fst'.prod (const []))
  have change := rat_sub' (contribution_time hz hk ht hf ha skip) base
  exact rat_add' (ComputableInPolyTime.ite same base (const 0))
    (ComputableInPolyTime.ite r change (const 0))

end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.marginal_time
