import CloudCoverCanonicalFlood
import CloudCoverJoinTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Paper.DirectedLP.PhysicalData
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex Fair
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

abbrev graphCode := encPair nodeCode linksCode
abbrev walkCode := encPair graphCode encNat

section
attribute [local irreducible] encUnary encNat encList encPair

theorem near_poly :
    ComputableInPolyTime (fun p : (Edges × Bits) × ℕ => near p.1.1 p.1.2 p.2)
      (encPair (encPair linksCode nodeCode) encNat) encBool := by
  have p := fst (encPair linksCode nodeCode) encNat
  have x := snd (encPair linksCode nodeCode) encNat
  have z := fst (encPair linksCode encNat) encNat
  have y := snd (encPair linksCode encNat) encNat
  exact bool_or' (contains p.snd' x)
    (anyWith (contains z.fst' (y.prod z.snd')) (p.fst'.prod x) p.snd')

attribute [local irreducible] near

theorem advance_poly :
    ComputableInPolyTime (fun p : (Digraph × ℕ) × Bits => advance p.1.1 p.2)
      (encPair walkCode nodeCode) nodeCode := by
  have v := (fst walkCode nodeCode).fst'
  exact filterWith near_poly (v.snd'.prod (snd walkCode nodeCode)) v.fst'

attribute [local irreducible] advance

theorem flood_poly :
    ComputableInPolyTime (fun p : Digraph × ℕ => flood p.1 p.2) walkCode nodeCode := by
  have v := (fst graphCode encNat).fst'
  have steps := (length_list encNat).comp v
  have start := (cons encNat).comp ((snd graphCode encNat).prod (const []))
  refine iterateWithInput_of_bounded_growth (step:=fun p : Digraph × ℕ => advance p.1)
    steps start advance_poly (growth:=fun p => (nodeCode p.1.1).length)
    ⟨v.polyBounded_length,fun p us => ?_⟩
  unfold advance
  exact (length_encList_sublist encNat List.filter_sublist).trans (Nat.le_add_left _ _)

end
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.flood_poly
