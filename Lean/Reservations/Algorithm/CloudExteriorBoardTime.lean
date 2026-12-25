import CloudExteriorSingleTime
import CloudExteriorBoard
import CloudExteriorForestTime
import CloudJointMarketTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1500000
set_option maxRecDepth 8700
attribute [local irreducible] encRat encUnary encList encPair encBool encNat encBits
    size inside outward inward entry rest childWeight Paper.Cable.Market.best
variable {α : Type} {src : α ↪ List Bool} {n k : α → ℕ} {xs costs : α → List ℚ}
    {P U : α → Cell} {L F : α → List Pair} {s : α → ℚ} {a : α → Edit}
    {r : α → Line}

abbrev editEnc := encPair encBool (encPair nodeCode (encPair encBool pairEnc))

theorem within_time (hl : ComputableInPolyTime L src bookEnc)
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun w => (L w).filter (inward (P w) (U w))) src bookEnc := by
  have j := fst src pairEnc
  exact filterWith (inward_time (hp.comp j) (hu.comp j) (snd src pairEnc)) id' hl

theorem outer_time (hl : ComputableInPolyTime L src bookEnc)
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun w => (L w).filter (outward (P w) (U w))) src bookEnc := by
  have j := fst src pairEnc
  exact filterWith (outward_time (hp.comp j) (hu.comp j) (snd src pairEnc)) id' hl

theorem internal_time (hl : ComputableInPolyTime L src bookEnc)
    (hp : ComputableInPolyTime P src nodeCode) :
    ComputableInPolyTime (fun w => (L w).filter (inside (P w))) src bookEnc :=
  filterWith (inside_time (hp.comp (fst src pairEnc)) (snd src pairEnc)) id' hl

theorem activeRow_time (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime L src bookEnc)
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun w => activeRow (n w) (L w) (P w) (U w)) src encBool := by
  have A := (length_list pairEnc).comp (internal_time hl hp)
  have B := (length_list pairEnc).comp (outer_time hl hp hp)
  have C := (length_list pairEnc).comp (outer_time hl hp hu)
  have cap := bool_not.comp (unary_lt' (const 21) B)
  refine (bool_and' (bool_and' (decide_eq' (unary_add' A (const 1)) (size_time hn hp)) cap)
    (decide_eq' C (const 1))).of_enc_eq fun w => ?_
  simp [activeRow]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,not_lt]

theorem repairCount_time (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime L src bookEnc)
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun w => repairCount (n w) (L w) (P w) (U w)) src encUnary := by
  have A := rest_time hp hu
  exact unary_sub' (unary_sub' (size_time hn A) (const 1))
    ((length_list pairEnc).comp (internal_time hl A))

theorem markup_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hs : ComputableInPolyTime s src encRat) (hl : ComputableInPolyTime L src bookEnc) :
    ComputableInPolyTime (fun w => markup (n w) (costs w) (s w) (L w)) src encRat := by
  have j := fst src pairEnc
  exact rationalSum_poly.comp (mapWithInput
    (f:=fun w e => entry (n w) (costs w) e - s w) hl
    (rat_sub' (entry_time (hn.comp j) (hc.comp j) (snd src pairEnc)) (hs.comp j)))

theorem permitted_time (nine b : Bool) (hn : ComputableInPolyTime n src encUnary)
    (hk : ComputableInPolyTime k src encUnary) :
    ComputableInPolyTime (fun w => permitted nine (n w) (k w) b) src encBool := by
  have z := decide_eq' hn (const 0)
  have o := decide_eq' hn (const 1)
  exact ite' (encC:=encBool) (const nine) (bool_and' z (const (!b))) (ite_decide (decide_eq' hk (const 1))
    (bool_or' z (bool_and' o (const (!b))))
    (bool_or' (bool_and' z (const (!b))) (bool_and' o (const b))))

theorem menu_time (b : Bool) (hn : ComputableInPolyTime n src encUnary)
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun w => menu (n w) (P w) (U w) b) src (encList editEnc) := by
  have old := within_time (pairs_poly.comp hn) hp hu
  have e := snd nodeCode pairEnc
  exact mapWith ((const true).prod ((fst nodeCode pairEnc).prod ((const b).prod e))) hu old

attribute [local irreducible] activeRow permitted menu repairCount markup
theorem ordersFor_time (nine : Bool) (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime L src bookEnc) (hf : ComputableInPolyTime F src bookEnc)
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun w => ordersFor nine (n w) (L w) (F w) (P w) (U w))
      src (encList editEnc) := by
  have N := (length_list pairEnc).comp (outer_time hf hp hu)
  have k := (length_list pairEnc).comp (within_time hl hp hu)
  have row := fun b => (permitted_time nine b N k).ite (menu_time b hn hp hu) (const [])
  exact (activeRow_time hn hl hp hu).ite ((listAppend editEnc).comp
    ((row false).prod (row true))) (const [])

attribute [local irreducible] ordersFor
theorem orders_time (nine : Bool) (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime L src bookEnc) (hf : ComputableInPolyTime F src bookEnc)
    (hr : ComputableInPolyTime r src lineEnc) :
    ComputableInPolyTime (fun w => orders nine (n w) (L w) (F w) (r w))
      src (encList editEnc) := by
  have j := fst src nodeCode
  have f := ordersFor_time nine (hn.comp j) (hl.comp j) (hf.comp j)
    (hr.snd'.fst'.comp j) (snd src nodeCode)
  exact (cons editEnc).comp ((const skipEdit).prod (flatMapWith f id' hr.snd'.snd'))

theorem freshEdges_time (ha : ComputableInPolyTime a src editEnc) :
    ComputableInPolyTime (fun w => freshEdges (a w)) src bookEnc :=
  ha.snd'.snd'.fst'.ite ((cons pairEnc).comp (ha.snd'.snd'.snd'.prod (const []))) (const [])

theorem wages_time (nine : Bool) (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hl : ComputableInPolyTime L src bookEnc) (hr : ComputableInPolyTime r src lineEnc)
    (ha : ComputableInPolyTime a src editEnc) :
    ComputableInPolyTime (fun w => wages nine (n w) (xs w) (costs w) (L w) (r w) (a w))
      src encRat := by
  have P := hr.snd'.fst'
  have U := ha.snd'.fst'
  have old := within_time hl P U
  have N := (length_list pairEnc).comp old
  have z := childWeight_time hn hx P U
  have y := entry_time hn hc ha.snd'.snd'.snd'
  have s := hr.fst'
  have p := markup_time hn hc s old
  have cap := ratMin_time p (rat_mul' s (const Column.rho))
  have sz := rat_mul' s z
  have extra := rat_sub' y s
  have swap := ha.snd'.snd'.fst'
  have k := rat_natCast.comp (unary_to_binary.comp (repairCount_time (unary_add' hn (const 1)) hl P U))
  have u := rat_add' (rat_add' (rat_mul' (rat_add' s cap) z)
    (swap.ite (rat_sub' (rat_add' sz cap) extra) (const 0))) (ite' (encC:=encBool) (const nine) sz (const 0))
  have loss := rat_mul' (rat_mul' (rat_mul' (const 4) s) (const Column.rho)) k
  have m := swap.ite (rat_sub' (rat_sub' sz loss) extra)
    (rat_add' (rat_sub' (rat_mul' (rat_mul' (const 2) s) z) loss) (rat_mul' (const 2) p))
  exact ha.fst'.ite (ite_decide (decide_eq' N (const 1)) u m) (const 0)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.orders_time
#print axioms Reservations.Exterior.Code.wages_time
