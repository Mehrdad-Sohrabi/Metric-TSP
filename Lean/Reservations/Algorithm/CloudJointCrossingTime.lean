import CloudJointCrossing
import CloudJointProbeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for a marker crossing -/
namespace Reservations.Paper.Cable.Crossing
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 970000
set_option maxRecDepth 9300

abbrev sides := encPair nodeCode nodeCode
abbrev allowCode := encPair sides linksCode
abbrev denyCode := encPair encUnary allowCode
abbrev lowerCode := encPair PathBoard.dataCode indexCode
abbrev testCode := encPair lowerCode (encPair indexCode linksCode)

section
attribute [local irreducible] encBits encPair encList encRat encNat encUnary PathBoard.search

theorem mirrored_poly : ComputableInPolyTime mirrored linksCode linksCode := by
  have u := fst encNat encNat
  have v := snd encNat encNat
  have swap := ComputableInPolyTime.map (v.prod u)
  have all := (listAppend indexCode).comp (id'.prod swap)
  exact (ComputableInPolyTime.filter (u.bne v)).comp all

theorem ends_poly :
    ComputableInPolyTime (fun q : (ℕ × Rows) × Index => ends q.1.1 q.1.2 q.2)
      lowerCode sides := by
  have p := fst PathBoard.dataCode indexCode
  have e := snd PathBoard.dataCode indexCode
  have data := p.fst'.prod (mirrored_poly.comp p.snd')
  exact (PathBoard.search_poly.comp (data.prod e.fst')).prod
    (PathBoard.search_poly.comp (data.prod e.snd'))

theorem crosses_poly :
    ComputableInPolyTime (fun q : (City × City) × Index => crosses q.1 q.2)
      (encPair sides indexCode) encBool := by
  have p := fst sides indexCode
  have e := snd sides indexCode
  exact bool_or' (bool_and' (contains p.fst' e.fst') (contains p.snd' e.snd'))
    (bool_and' (contains p.fst' e.snd') (contains p.snd' e.fst'))

theorem absent_poly :
    ComputableInPolyTime (fun q : (((City × City) × Rows) × ℕ) × ℕ =>
      Crossing.absent q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair allowCode encNat) encNat) encBool := by
  have p := fst (encPair allowCode encNat) encNat
  have l := p.fst'.snd'
  have u := p.snd'
  have v := snd (encPair allowCode encNat) encNat
  have a := bool_or' (contains l (u.prod v)) (contains l (v.prod u))
  exact bool_and' a (bool_not.comp (crosses_poly.comp (p.fst'.fst'.prod (u.prod v))))

theorem rejects_poly :
    ComputableInPolyTime (fun q : (ℕ × (City × City) × Rows) × ℕ =>
      rejects q.1.1 q.1.2.1 q.1.2.2 q.2) (encPair denyCode encNat) encBool := by
  have t := fst denyCode encNat
  have u := snd denyCode encNat
  have hits := filterWith absent_poly (t.snd'.prod u) (binary_range.comp t.fst')
  exact bool_not.comp ((listIsEmpty' encNat).comp hits)

attribute [local irreducible] ends rejects crosses

theorem check_poly :
    ComputableInPolyTime (fun q : ((ℕ × Rows) × Index) × Index × Rows =>
      check q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) testCode encBool := by
  have t := fst lowerCode (encPair indexCode linksCode)
  have f := snd lowerCode (encPair indexCode linksCode)
  have p := ends_poly.comp t
  have n := t.fst'.fst'
  have no := filterWith rejects_poly (n.prod (p.prod f.snd')) (binary_range.comp n)
  exact bool_and' (crosses_poly.comp (p.prod f.fst')) ((listIsEmpty' encNat).comp no)
end
end Reservations.Paper.Cable.Crossing
#print axioms Reservations.Paper.Cable.Crossing.check_poly
