import CloudCoverCompression
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A signed integer dependence among the Boolean observations, with
one extra coordinate for total mass. No incoming mass is supplied to
this calculation. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP
set_option maxHeartbeats 1800000
set_option maxRecDepth 9400

abbrev Tags := List (List Bool)
abbrev Direction := ℕ → Tags → List Pair
abbrev tagsEnc := encList (encList encBool)
abbrev dirInputEnc := encPair encUnary tagsEnc

def DirectionPoly (f : Direction) : Prop :=
  ComputableInPolyTime (fun p : ℕ × Tags => f p.1 p.2) dirInputEnc linksCode

noncomputable section
def diffAt (z : List Pair) (i : ℕ) : ℝ :=
  ((z.getD i (0,0)).1:ℝ) - ((z.getD i (0,0)).2:ℝ)

structure DirectionExact (f : Direction) : Prop where
  valid : ∀ n v, n+1 < v.length → (∀ q ∈ v, q.length = n) →
    let z := f n v
    z.length = v.length ∧
    (∃ j < v.length, 0 < diffAt z j) ∧
    ((List.range v.length).map (diffAt z)).sum = 0 ∧
    ∀ k < n, ((List.range v.length).map fun i =>
      if (v.getD i []).getD k false then diffAt z i else 0).sum = 0
end

end Reservations.Paper.Fair.Search
