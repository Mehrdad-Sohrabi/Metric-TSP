import CloudSoftContributionTime
import CloudSoftObjective
import CloudSoftMenuTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial-time optimization for a fixed ordinary or bypass block -/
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

attribute [local irreducible] Sections.links Measure.adjacent Ribbon.adjacent distinctCells
  pool marginal number Polygon.optimize

theorem sites_time {n : α → ℕ}
    (hn : ComputableInPolyTime n src encUnary) (hl : ComputableInPolyTime L src itemsCode) :
    ComputableInPolyTime (fun i => sites (n i) (L i)) src nodesCode :=
  distinctCells_poly.comp (hn.prod ((ComputableInPolyTime.map (fst nodeCode sidesCode)).comp hl))

theorem contact_time (hv : ComputableInPolyTime v src rateCode)
    (ha : ComputableInPolyTime a src itemCode) (hu : ComputableInPolyTime u src itemCode) :
    ComputableInPolyTime (fun i => contact (v i) (a i) (u i)) src encBool :=
  bool_or' (equalCity_poly.comp ((hv.fst'.fst'.prod ha.fst').prod hu.fst'))
    (Measure.adjacent_poly.comp (hv.prod (ha.fst'.prod hu.fst')))

theorem conflict_time (ht : ComputableInPolyTime t src trailCode)
    (ha : ComputableInPolyTime a src itemCode) (hu : ComputableInPolyTime u src itemCode) :
    ComputableInPolyTime (fun i => conflict (t i) (a i) (u i)) src encBool :=
  Ribbon.adjacent_poly.comp (ht.fst'.prod (ha.fst'.prod hu.fst'))

attribute [local irreducible] sites contact conflict
theorem effective (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (he : ComputableInPolyTime es src linksCode)
    (hf : ComputableInPolyTime F src nodesCode) (hm : ComputableInPolyTime mask src nodesCode) :
    Polygon.Menu.Effective src itemCode (fun i => objective (z i) (K i) (T i) (es i) (F i) (mask i)) := by
  have v := hz.fst'.fst'.fst'
  have n := v.fst'.fst'
  have edges := Sections.links_poly.comp ht
  have t := (n.prod edges).prod hk
  have r := hz.fst'.prod (hk.prod edges)
  have items := pool_time r hf hm he
  have W := sites_time n items
  have count := (length_list nodeCode).comp W
  refine ⟨items,unary_mul' count (unary_add' count (const 1)),?_,?_,?_,?_⟩
  · intro γ dst p x hp hx
    exact number_time (v.comp hp) (t.comp hp) (W.comp hp) hx.fst'
  · intro γ dst p x y hp hx hy
    exact contact_time (v.comp hp) hx hy
  · intro γ dst p x y hp hx hy
    exact conflict_time (t.comp hp) hx hy
  intro γ dst p x y hp hx hy
  exact marginal_time (hz.comp hp) (hk.comp hp) (ht.comp hp) (hf.comp hp) hx hy

theorem optimize_time (hz : ComputableInPolyTime z src tenderCode)
    (hk : ComputableInPolyTime K src nodesCode) (ht : ComputableInPolyTime T src (encList rowEnc))
    (he : ComputableInPolyTime es src linksCode)
    (hf : ComputableInPolyTime F src nodesCode) (hm : ComputableInPolyTime mask src nodesCode) :
    ComputableInPolyTime (fun i => optimize (z i) (K i) (T i) (es i) (F i) (mask i)) src itemsCode :=
  (effective hz hk ht he hf hm).winners_time

end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.optimize_time
#print axioms Reservations.Paper.Ribbon.optimize_congr
