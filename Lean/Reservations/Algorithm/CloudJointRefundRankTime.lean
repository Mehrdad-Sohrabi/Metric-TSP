import CloudJointRefundRank
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for ordered priority comparisons -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP OldRows Flex Flex.Measure Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 10200

abbrev labelCode := encPair programCode indexCode
section
attribute [local irreducible] encRat encList encPair encUnary encBool encNat chargedHere
  Column.mu OldRows.sequence mirror edgeEntry

theorem price_poly : ComputableInPolyTime price sampleCode encRat :=
  rat_div' (id' (encIn:=sampleCode)).fst'.snd'.fst' (const Column.mu)

theorem amount_poly :
    ComputableInPolyTime (fun x : Program × Index => amount x.1 x.2) labelCode encRat := by
  have v := (fst programCode indexCode).fst'.fst'
  exact priceLookup_poly v.fst' v.snd'.fst' (snd programCode indexCode)

attribute [local irreducible] price amount

theorem billed_poly :
    ComputableInPolyTime (fun x : (Program × Index) × Sample => billed x.1.1 x.1.2 x.2)
      (encPair labelCode sampleCode) encBool := by
  have p := fst labelCode sampleCode
  have s := snd labelCode sampleCode
  have all := sequence_poly.comp p.fst'.snd'
  exact chargedHere_poly.comp (((all.prod s).prod ((price_poly.comp s).prod
    (amount_poly.comp p))).prod p.snd')

attribute [local irreducible] billed

theorem time_poly :
    ComputableInPolyTime (fun x : Program × Index => time x.1 x.2)
      labelCode encNat := by
  have rows := sequence_poly.comp (fst programCode indexCode).snd'
  have subset := filterWith billed_poly id' rows
  have idx := binary_add' (id' (encIn:=sampleCode)).fst'.fst'.fst' (const 1)
  exact listGetD_binary (encA:=encNat) 0 ((ComputableInPolyTime.map idx).comp subset) (const 0)

theorem firstLabels_poly : ComputableInPolyTime firstLabels programCode linksCode := by
  have rows := sequence_poly.comp (snd firstCode OldRows.sourcesCode)
  exact MarkerBuild.mirror_poly.comp ((ComputableInPolyTime.map
    (id' (encIn:=sampleCode)).snd'.snd'.fst').comp rows)

theorem secondLabels_poly : ComputableInPolyTime secondLabels programCode linksCode := by
  have rows := sequence_poly.comp (snd firstCode OldRows.sourcesCode)
  exact MarkerBuild.mirror_poly.comp ((ComputableInPolyTime.map
    (id' (encIn:=sampleCode)).snd'.snd'.snd'.fst').comp rows)

attribute [local irreducible] firstLabels secondLabels time

theorem rank_poly :
    ComputableInPolyTime (fun x : Program × Index => rank x.1 x.2)
      labelCode encNat := by
  have a := fst programCode indexCode
  have e := snd programCode indexCode
  have x := binary_mul.comp ((const 3).prod time_poly)
  exact binary_add' x (ite' (contains (firstLabels_poly.comp a) e) (const 0)
    (ite' (contains (secondLabels_poly.comp a) e) (const 1) (const 2))
  )

attribute [local irreducible] rank

theorem precedes_poly :
    ComputableInPolyTime (fun x : (Program × Index) × Index => precedes x.1.1 x.1.2 x.2)
      (encPair labelCode indexCode) encBool := by
  have p := fst labelCode indexCode
  have f := snd labelCode indexCode
  have x := rank_poly.comp (p.fst'.prod f)
  have y := rank_poly.comp p
  have u := minmax_poly.comp f
  have v := minmax_poly.comp p.snd'
  have tie := bool_or' (binary_lt' u.fst' v.fst') (bool_and' (decide_eq' u.fst' v.fst')
    (binary_lt' u.snd' v.snd'))
  exact bool_or' (binary_lt' x y) (bool_and' (decide_eq' x y) tie)

end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.precedes_poly
