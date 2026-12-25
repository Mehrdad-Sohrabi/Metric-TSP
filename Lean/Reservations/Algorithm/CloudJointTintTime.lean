import CloudJointTint
import CloudJointMachineTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Closure of the traced incidence lists in polynomial time -/
namespace Reservations.Paper.Cable.Coloring
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1450000
set_option maxRecDepth 8000

abbrev netsCode := encList linksCode
abbrev nearCode := encPair indexCode linksCode
abbrev scanCode := encPair netsCode linksCode
abbrev graphCode := encPair indexCode netsCode

section
attribute [local irreducible] encPair encList encNat encUnary

theorem near_poly :
    ComputableInPolyTime (fun x : (Key × List Key) × List Key => near x.1.1 x.1.2 x.2)
      (encPair nearCode linksCode) encBool := by
  have a := fst nearCode linksCode
  have b := snd nearCode linksCode
  have incl := contains (fst linksCode indexCode) (snd linksCode indexCode)
  have hit := filterWith incl a.snd' b
  exact bool_and' (contains b a.fst') (bool_not.comp ((listIsEmpty' indexCode).comp hit))

attribute [local irreducible] near
theorem touched_poly :
    ComputableInPolyTime (fun x : (Nets × List Key) × Key => touched x.1.1 x.1.2 x.2)
      (encPair scanCode indexCode) encBool := by
  have a := fst scanCode indexCode
  have b := snd scanCode indexCode
  have hit := filterWith near_poly (b.prod a.snd') a.fst'
  exact bool_or' (contains a.snd' b) (bool_not.comp ((listIsEmpty' linksCode).comp hit))

theorem symbols_poly :
    ComputableInPolyTime (fun x : Key × Nets => symbols x.1 x.2) graphCode linksCode :=
  (cons indexCode).comp ((fst indexCode netsCode).prod ((flatten indexCode).comp
    (snd indexCode netsCode)))

attribute [local irreducible] touched symbols
theorem delta_poly :
    ComputableInPolyTime (fun x : (Key × Nets) × List Key => delta x.1.1 x.1.2 x.2)
      (encPair graphCode linksCode) linksCode := by
  have a := fst graphCode linksCode
  have b := snd graphCode linksCode
  exact filterWith touched_poly (a.snd'.prod b) (symbols_poly.comp a)

attribute [local irreducible] delta
theorem connected_poly :
    ComputableInPolyTime (fun x : Key × Nets => connected x.1 x.2)
      graphCode linksCode := by
  have init := (cons indexCode).comp ((fst indexCode netsCode).prod (const []))
  have len := (length_list indexCode).comp symbols_poly
  refine iterateWithInput_of_bounded_growth
    (step:=fun x : Key × Nets => delta x.1 x.2)
    len init delta_poly (growth:=fun x => (linksCode (symbols x.1 x.2)).length)
    ⟨symbols_poly.polyBounded_length,fun x s => ?_⟩
  unfold delta
  exact (length_encList_sublist indexCode List.filter_sublist).trans (Nat.le_add_left _ _)

end
end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.connected_poly
