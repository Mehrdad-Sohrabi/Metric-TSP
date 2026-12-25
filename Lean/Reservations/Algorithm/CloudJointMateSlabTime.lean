import CloudJointMateSlab
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The slab test scans the contact list independently for each physical label. -/

namespace Reservations.Paper.Cable.Mate.Post
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime ChoicesAt
set_option maxHeartbeats 1900000
set_option maxRecDepth 11600

open MetricTSP

abbrev fixedCode := encPair scheduleCode pairRowsCode
abbrev initialCode := encPair Due.bookCode linksCode
abbrev allCode := encPair (encPair initialCode Due.tableCode) pairRowsCode
abbrev slabCode := encPair allCode Due.entryCode
abbrev crossingCode := encPair Due.entryCode indexCode

section
attribute [local irreducible] encPair encList encNat encUnary encBool encRat encBits
  specials mirror Refund.amount Refund.time Due.sameLevel hit Column.mu

theorem fixedRows_poly : ComputableInPolyTime
    (fun p : ((Due.Trial × List Due.Entry) × List Due.Entry) × List PairRow =>
      fixedRows p.1.1.1 p.1.1.2 p.1.2 p.2) fixedCode linksCode := by
  have q := fst scheduleCode pairRowsCode
  have ord := (listReverse pairRowCode).comp (snd scheduleCode pairRowsCode)
  have e := (ComputableInPolyTime.map (id' (encIn:=srcCode)).fst').comp (specials_poly.comp q)
  have a := (ComputableInPolyTime.map (id' (encIn:=pairRowCode)).snd'.fst').comp ord
  have b := (ComputableInPolyTime.map (id' (encIn:=pairRowCode)).snd'.snd').comp ord
  exact (listAppend indexCode).comp (((listAppend indexCode).comp (e.prod a)).prod b)

attribute [local irreducible] fixedRows

theorem allRows_poly : ComputableInPolyTime
    (fun p : (((Due.Trial × List Due.Entry) × Rows) × List Due.Entry) × List PairRow =>
      allRows p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) allCode linksCode := by
  have q := id' (encIn:=allCode)
  have h := q.fst'.fst'
  have x := (h.fst'.prod q.fst'.snd').prod q.snd'
  exact (listAppend indexCode).comp (h.snd'.prod (fixedRows_poly.comp x))

theorem violates_poly : ComputableInPolyTime
    (fun p : (Due.Entry × Index) × Due.Entry => violates p.1.1 p.1.2 p.2)
    (encPair crossingCode Due.entryCode) encBool := by
  have x := fst crossingCode Due.entryCode
  have w := snd crossingCode Due.entryCode
  exact bool_and' (Due.sameLevel_poly.comp (x.fst'.prod w))
    (hit_poly.comp (w.snd'.fst'.snd'.prod x.snd'))

attribute [local irreducible] violates allRows

theorem onSlab_poly : ComputableInPolyTime
    (fun p : ((Due.Trial × List Due.Entry) × Due.Entry) × Index =>
      onSlab p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair Due.serviceCode indexCode) encBool := by
  have q := fst Due.serviceCode indexCode
  have e := snd Due.serviceCode indexCode
  have req := q.fst'.fst'.fst'.prod e
  have amount := Refund.amount_poly.comp req
  have lower := q.snd'.fst'.fst'.fst'
  have upper := rat_mul' (const Column.mu) lower
  have age := bool_or' (rat_lt' amount lower) (decide_eq' (Refund.time_poly.comp req) (const 0))
  have bad := filterWith violates_poly (q.snd'.prod e) q.fst'.snd'
  exact bool_and' (rat_lt' amount upper) (bool_and' age ((listIsEmpty' Due.entryCode).comp bad))

attribute [local irreducible] onSlab

theorem slabRows_poly : ComputableInPolyTime
    (fun p : ((((Due.Trial × List Due.Entry) × Rows) × List Due.Entry) × List PairRow) × Due.Entry =>
      slabRows p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    slabCode linksCode := by
  have q := fst allCode Due.entryCode
  have x := q.fst'.fst'.fst'.prod (snd allCode Due.entryCode)
  exact filterWith onSlab_poly x (MarkerBuild.mirror_poly.comp (allRows_poly.comp q))
end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.slabRows_poly
