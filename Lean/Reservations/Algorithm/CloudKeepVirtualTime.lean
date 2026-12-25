import CloudKeepVirtual
import CloudKeepMinimumTime
import CloudKeepHeadTime
import CloudKeepEdgeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # All paid virtual heads in polynomial time under the specified tie order -/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut DirectedLP Turing Turing.MultiTapeTM ComputableInPolyTime MetricTSP
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

abbrev Geo := ((ℕ × ℕ) × Cells) × List ℚ
abbrev PaidInput := Geo × List Route
abbrev geoCode := encPair addressCode ratListEnc
abbrev paidInputCode := encPair geoCode routesCode

def locateHead (p : Geo) (q : Route) :=
  readHead p.1.1.1 p.1.1.2 p.1.2 q (endpoint p.1.1.1 p.2 q)

def paidRow (p : PaidInput) (q : Route) :=
  (p.2.filter (reversed p.1.1.1.1 q)).map fun q' => (locateHead p.1 q, locateHead p.1 q')

def paidEdges (p : PaidInput) := p.2.flatMap (paidRow p)

section
attribute [local irreducible] encUnary encNat encRat encList encPair readHead endpoint

theorem reversed_poly :
    ComputableInPolyTime (fun p : (ℕ × Route) × Route => reversed p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary routeCode) routeCode) encBool := by
  have p := fst (encPair encUnary routeCode) routeCode
  have q := snd (encPair encUnary routeCode) routeCode
  exact bool_and' (equalCity_poly.comp ((p.fst'.prod p.snd'.fst'.fst').prod q.fst'.snd'))
    (equalCity_poly.comp ((p.fst'.prod p.snd'.fst'.snd').prod q.fst'.fst'))

theorem locateHead_poly :
    ComputableInPolyTime (fun p : Geo × Route => locateHead p.1 p.2)
      (encPair geoCode routeCode) nodeCode := by
  have p := fst geoCode routeCode
  have q := snd geoCode routeCode
  have u := endpoint_poly.comp ((p.fst'.fst'.fst'.prod p.snd').prod q)
  exact readHead_poly.comp (p.fst'.prod (q.prod u))

theorem paidRow_poly :
    ComputableInPolyTime (fun p : PaidInput × Route => paidRow p.1 p.2)
      (encPair paidInputCode routeCode) rowsOfSides := by
  have p := fst paidInputCode routeCode
  have q := snd paidInputCode routeCode
  have joined := filterWith reversed_poly (p.fst'.fst'.fst'.fst'.prod q) p.snd'
  have a := fst (encPair geoCode nodeCode) routeCode
  have b := snd (encPair geoCode nodeCode) routeCode
  have pair := a.snd'.prod (locateHead_poly.comp (a.fst'.prod b))
  exact mapWith pair (p.fst'.prod (locateHead_poly.comp (p.fst'.prod q))) joined

theorem paidEdges_poly : ComputableInPolyTime paidEdges paidInputCode rowsOfSides :=
  flatMapWith paidRow_poly id' (snd geoCode routesCode)

end

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d}
    {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}
    {r : Fin n} {K : Cells} {U : List Route} {cs : List ℚ}
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

theorem paidEdges_spec (hT : IsKruskal (-c) T)
    (hk : ListsFamily (Ret d hn keep htop hsingle) K) (hu : Routed hn C por r U)
    (hc : edgeVec n cs = c) (tie : FirstMinimum d) :
    ListsPaid (chainHeads hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C por hT r)
      (paidEdges ((((n,r.val),K),cs),U)) :=
  virtualPaid_spec (city:=endpoint n cs) hT hk hu fun _ _ _ h => h.endpoint_eq hc tie

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.paidEdges_spec
#print axioms Reservations.Paper.Flex.paidEdges_poly
