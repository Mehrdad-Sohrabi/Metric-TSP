import CloudSoftList
import CloudSoftRouteTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Running time of component numbering -/
namespace Reservations.Paper.Ribbon
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Flex.Measure
set_option maxHeartbeats 2050000
set_option maxRecDepth 9100

attribute [local irreducible] encNat encRat encUnary encList encPair equalCity listedIn path
variable {α : Type} {src : α ↪ List Bool} {t : α → Trail}
    {a b i : α → Cell} {K : α → Cells} {v : α → Rate}

theorem endpoint_time (ht : ComputableInPolyTime t src trailCode)
    (hk : ComputableInPolyTime K src nodesCode)
    (ha : ComputableInPolyTime a src nodeCode) (hb : ComputableInPolyTime b src nodeCode) :
    ComputableInPolyTime (fun z => endpoint (t z) (K z) (a z) (b z)) src encBool := by
  have n := ht.fst'.fst'
  have out := bool_not.comp (listedIn_poly.comp ((n.prod hk).prod hb))
  have ne := bool_not.comp (equalCity_poly.comp ((n.prod ha).prod hb))
  have p := fst src nodeCode
  have seen := seesWith
    (path_time (ht.comp p) (ha.comp p) (hb.comp p) (snd src nodeCode)) id' hk
  exact bool_and' out (bool_and' ne (bool_not.comp seen))

attribute [local irreducible] endpoint
theorem anchor_time (ht : ComputableInPolyTime t src trailCode)
    (hk : ComputableInPolyTime K src nodesCode) (ha : ComputableInPolyTime a src nodeCode) :
    ComputableInPolyTime (fun z => anchor (t z) (K z) (a z)) src encBool := by
  have n := ht.fst'.fst'
  have out := bool_not.comp (listedIn_poly.comp ((n.prod hk).prod ha))
  have p := fst src nodeCode
  have seen := seesWith
    (endpoint_time (ht.comp p) (hk.comp p) (ha.comp p) (snd src nodeCode)) id' ht.snd'
  exact bool_and' out seen

attribute [local irreducible] anchor
theorem first_time {β : Type} {enc : β ↪ List Bool} {L : α → List β}
    (h : ComputableInPolyTime L src (encList enc)) (d : β) :
    ComputableInPolyTime (fun z => (L z).getD 0 d) src enc :=
  (listGetD (encA:=enc) (encL:=encList enc) d).comp (h.prod (const 0))

theorem start_time (ht : ComputableInPolyTime t src trailCode)
    (hk : ComputableInPolyTime K src nodesCode) :
    ComputableInPolyTime (fun z => start (t z) (K z)) src nodeCode := by
  have p := fst src nodeCode
  exact first_time (filterWith
    (anchor_time (ht.comp p) (hk.comp p) (snd src nodeCode)) id' ht.snd') []

theorem rank_time (ht : ComputableInPolyTime t src trailCode)
    (hk : ComputableInPolyTime K src nodesCode) (ha : ComputableInPolyTime a src nodeCode)
    (hi : ComputableInPolyTime i src nodeCode) :
    ComputableInPolyTime (fun z => rank (t z) (K z) (a z) (i z)) src encUnary := by
  have p := fst src nodeCode
  exact (length_list nodeCode).comp (filterWith
    (path_time (ht.comp p) (ha.comp p) (snd src nodeCode) (hi.comp p)) id' hk)

attribute [local irreducible] rank start component

theorem number_time (hv : ComputableInPolyTime v src rateCode)
    (ht : ComputableInPolyTime t src trailCode)
    (hk : ComputableInPolyTime K src nodesCode) (hi : ComputableInPolyTime i src nodeCode) :
    ComputableInPolyTime (fun z => number (v z) (t z) (K z) (i z)) src encUnary := by
  have comp := component_time hv hk hi
  have small := rank_time ht comp (start_time ht comp) hi
  have big := unary_mul' (idxOfWithInput hk (first_time comp []))
    (unary_add' ((length_list nodeCode).comp hk) (const 1))
  exact unary_add' (unary_add' big small) (const 1)

end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.number_time
