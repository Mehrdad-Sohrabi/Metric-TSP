import CloudExteriorChooseTwo
import CloudExteriorPaintTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Running time of the pair of explicit unit-reservation scripts. -/
noncomputable section
namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1460000
set_option maxRecDepth 9200

abbrev taggedEnc := encPair bookEnc bundleEnc
attribute [local irreducible] encBool encUnary encNat encRat encPair encList encBits
  oldAt low inward outward

theorem interacts_time : ComputableInPolyTime
    (fun p : (ℕ × TaggedRow) × TaggedRow => interacts p.1.2 p.2)
    (encPair (encPair encUnary taggedEnc) taggedEnc) encBool := by
  let e := encPair taggedEnc taggedEnc
  have u := (fst e pairEnc).fst'.snd'
  have v := (fst e pairEnc).snd'.snd'
  have z := snd e pairEnc
  have hit := bool_and' (inward_time v.fst'.snd'.fst' v.snd'.fst'.snd'.fst' z)
    (outward_time u.fst'.snd'.fst' u.snd'.fst'.snd'.fst' z)
  have a := (fst (encPair encUnary taggedEnc) taggedEnc).snd'
  exact anyWith hit (a.prod (snd (encPair encUnary taggedEnc) taggedEnc)) a.fst'

attribute [local irreducible] interacts
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {costs : α → List ℚ}
  {book : α → List Pair} {A : α → List Bundle} {b : α → TaggedRow}

theorem twinBoard_time (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime book src bookEnc)
    (ha : ComputableInPolyTime A src (encList bundleEnc)) :
    ComputableInPolyTime (fun w => twinBoard (n w) (book w) (A w)) src (Paint.board taggedEnc) := by
  have one := decide_eq' ((length_list pairEnc).comp (oldAt_time
    (fst bookEnc bundleEnc) (snd bookEnc bundleEnc))) (const 1)
  have selected := filterWith one hl ha
  have tags := mapWith (id' (encIn:=taggedEnc)) hl selected
  exact (Paint.paint_time (bad:=fun _ => interacts) interacts_time).comp
    ((unary_add' hn (const 1)).prod tags)

theorem twinRow_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hb : ComputableInPolyTime b src taggedEnc) :
    ComputableInPolyTime (fun w => twinRow (n w) (costs w) (b w)) src actionEnc := by
  have e := low_time hn hc (oldAt_time hb.fst' hb.snd')
  have del := (cons pairEnc).comp (e.prod (const []))
  exact hb.snd'.fst'.snd'.fst'.prod (hb.snd'.snd'.fst'.snd'.fst'.prod
    (e.prod ((const true).prod (del.prod (const [])))))

attribute [local irreducible] twinBoard twinRow
theorem twins_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hl : ComputableInPolyTime book src bookEnc)
    (ha : ComputableInPolyTime A src (encList bundleEnc)) :
    ComputableInPolyTime (fun w => twins (n w) (costs w) (book w) (A w)) src
      (encPair scriptEnc scriptEnc) := by
  have board := twinBoard_time hn hl ha
  have j := fst src taggedEnc
  have f := twinRow_time (hn.comp j) (hc.comp j) (snd src taggedEnc)
  exact (mapWith f id' board.fst').prod (mapWith f id' board.snd'.fst')

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.twins_time
