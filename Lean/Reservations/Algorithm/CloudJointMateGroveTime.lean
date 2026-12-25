import CloudJointMateSeedTime
import CloudJointMateGrove
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial time for all selected internal trees -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

abbrev resultCode := encPair encRat (encPair nodeCode linksCode)
abbrev baseCode := encPair OldRows.programCode encRat
abbrev growCode := encPair baseCode paidCode
abbrev groveCode := encPair baseCode (encList paidCode)

section
attribute [local irreducible] encRat encNat encUnary encList encPair encBool edgePairs
  comesFirst admissible Market.vertices indices Due.limit

theorem available_poly : ComputableInPolyTime (fun x : Seed × ℚ => available x.1 x.2)
    bedCode linksCode :=
  filterWith admissible_poly id' (indices_poly.comp (fst seedCode encRat).fst'.fst'.fst')

attribute [local irreducible] available
theorem windowTree_poly :
    ComputableInPolyTime (fun x : (Seed × ℚ) × Index => windowTree x.1.1 x.1.2 x.2)
      bedEdgeCode treeCode := by
  have p := fst bedCode indexCode
  have e := snd bedCode indexCode
  have vs := Market.vertices_poly.comp p.fst'.fst'.fst'.fst'
  exact vs.prod (filterWith comesFirst_poly (p.fst'.prod e) (available_poly.comp p))

attribute [local irreducible] windowTree
theorem addNow_poly :
    ComputableInPolyTime (fun x : (Seed × ℚ) × Index => addNow x.1.1 x.1.2 x.2)
      bedEdgeCode encBool := by
  have e := snd bedCode indexCode
  have seen := layer_poly.comp (windowTree_poly.prod (e.fst'.prod e.fst'))
  exact bool_not.comp (contains seen e.snd')

attribute [local irreducible] addNow
theorem chosen_poly : ComputableInPolyTime (fun x : Seed × ℚ => chosen x.1 x.2)
    bedCode linksCode :=
  filterWith addNow_poly id' available_poly

attribute [local irreducible] chosen
theorem grow_poly :
    ComputableInPolyTime (fun x : (OldRows.Program × ℚ) × Job => grow x.1.1 x.1.2 x.2)
      growCode resultCode := by
  have b := fst baseCode paidCode
  have v := snd baseCode paidCode
  have p := b.fst'.fst'.prod v
  have q := Due.limit_poly.comp (v.fst'.prod b.snd')
  have inside := chosen_poly.comp (p.prod q)
  have yes := contains (fst linksCode indexCode) (snd linksCode indexCode)
  have all := binary_pairs.comp b.fst'.fst'.fst'.fst'
  exact v.fst'.prod (v.snd'.fst'.prod (filterWith yes inside all))

attribute [local irreducible] grow
theorem grove_poly :
    ComputableInPolyTime (fun x : (OldRows.Program × ℚ) × List Job => grove x.1.1 x.1.2 x.2)
      groveCode (encList resultCode) :=
  mapWith grow_poly (fst baseCode (encList paidCode)) (snd baseCode (encList paidCode))

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.grove_spec
#print axioms Reservations.Paper.Cable.Mate.grove_poly
