import CloudFlexTree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Cost of the child-tree traversals

The search has m iterations. Each state after a pass is a sublist
of the first m binary city indices, even on malformed input. The two
orientations are treated uniformly.
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000

abbrev nodeCode := encList encNat
abbrev nodesCode := encList nodeCode
abbrev indexCode := encPair encNat encNat
abbrev linksCode := encList indexCode
abbrev treeCode := encPair nodesCode linksCode
abbrev sidesCode := encPair nodeCode nodeCode
abbrev splitCode := encPair indexCode sidesCode
abbrev cutsCode := encList splitCode
abbrev taskCode := encPair treeCode indexCode
abbrev queryCode := encPair linksCode indexCode
abbrev stateCode := encPair taskCode nodeCode

section
attribute [local irreducible] encUnary encNat encList encPair

theorem binary_range : ComputableInPolyTime List.range encUnary nodeCode :=
  ((ComputableInPolyTime.map unary_to_binary).comp range).of_enc_eq fun n => by
    simp only [Function.comp_apply,List.map_id']

theorem adjacent_poly :
    ComputableInPolyTime (fun p : ((List Index × Index) × ℕ) × ℕ =>
      adjacent p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair queryCode encNat) encNat) encBool := by
  have hp := fst (encPair queryCode encNat) encNat
  have hi := hp.snd'
  have hj := snd (encPair queryCode encNat) encNat
  have ha := hp.fst'.snd'
  have he := hi.prod hj
  exact bool_and' (contains hp.fst'.fst' he) (bool_and' (he.bne ha) ((hj.prod hi).bne ha))

attribute [local irreducible] adjacent

theorem visited_poly :
    ComputableInPolyTime (fun p : ((Tree × Index) × Cell) × ℕ =>
      visited p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair stateCode encNat) encBool := by
  have hp := fst stateCode encNat
  have hi := snd stateCode encNat
  have ha := hp.fst'.fst'.snd'.prod hp.fst'.snd'
  have hf := filterWith adjacent_poly (ha.prod hi) hp.snd'
  exact bool_or' (contains hp.snd' hi) (bool_not.comp ((listIsEmpty' encNat).comp hf))

attribute [local irreducible] visited

theorem advance_poly :
    ComputableInPolyTime (fun p : (Tree × Index) × Cell => advance p.1.1 p.1.2 p.2)
      stateCode nodeCode := by
  have hn := (length_list nodeCode).comp (fst taskCode nodeCode).fst'.fst'
  exact filterWith visited_poly id' (binary_range.comp hn)

attribute [local irreducible] advance

theorem layer_poly :
    ComputableInPolyTime (fun p : Tree × Index => layer p.1 p.2 p.2.1 p.1.1.length)
      taskCode nodeCode := by
  have hn := (length_list nodeCode).comp (fst treeCode indexCode).fst'
  have hi := (cons encNat).comp ((snd treeCode indexCode).fst'.prod (const []))
  refine iterateWithInput_of_bounded_growth (step:=fun p : Tree × Index => advance p.1 p.2)
    hn hi advance_poly (growth:=fun p => (nodeCode (List.range p.1.1.length)).length)
    ⟨(binary_range.comp hn).polyBounded_length,fun p us => ?_⟩
  unfold advance
  exact (length_encList_sublist encNat List.filter_sublist).trans (Nat.le_add_left _ _)

attribute [local irreducible] layer

theorem half_poly :
    ComputableInPolyTime (fun p : Tree × Index => half p.1 p.2) taskCode nodeCode := by
  have hl := (fst treeCode indexCode).fst'
  have hget := listGetD_binary (encA:=nodeCode) [] (fst nodesCode encNat) (snd nodesCode encNat)
  exact (flatten encNat).comp (mapWith hget hl layer_poly)

attribute [local irreducible] half

theorem cut_poly :
    ComputableInPolyTime (fun p : Tree × Index => cut p.1 p.2) taskCode splitCode := by
  have ht := fst treeCode indexCode
  have he := snd treeCode indexCode
  have hr := half_poly.comp (ht.prod (he.snd'.prod he.fst'))
  exact he.prod (half_poly.prod hr)

theorem cuts_poly : ComputableInPolyTime cuts treeCode cutsCode :=
  mapWith cut_poly id' (snd nodesCode linksCode)

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.cuts_poly
