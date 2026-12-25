import CloudKeepAssemblyTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The directed program reads the same route table as the wall
test. Its entries are needed as well as their recorded effects. -/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut HeadSite HeadSite.Access MetricTSP
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

def channelsOf (p : Material) :=
  let v := p.1.1.1
  let B := p.2.2.1
  let K := (p.1.2.2,p.1.2.1.1)
  let J := paidLinks v (identify v.1 B p.2.2.2)
  setup v.1 p.1.1.2 K p.2.1 J

section
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair
  setup identify paidLinks

theorem channelsOf_time : ComputableInPolyTime channelsOf materialCode routesCode := by
  have a := fst featuresCode tableCode
  have t := snd featuresCode tableCode
  have p := a.snd'.fst'
  have b := t.snd'.fst'
  have v := a.fst'.fst'
  have nr := v.fst'.prod a.fst'.snd'
  have price := identify_poly.comp ((v.fst'.prod b).prod t.snd'.snd')
  have j := paidLinks_poly.comp (v.prod price)
  exact setup_poly.comp (((nr.prod (a.snd'.snd'.prod p.fst')).prod t.fst').prod j)
end

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {C : ChildTrees d} {M : d.Schedules hx}
    {r : Fin n} {en : Piece n → Prop} {m : Piece n → ℝ}
    {P : Marks} {T K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}
    {hn : 0 < n} {hc : IsMetric c}
    {cs xs : List ℚ} {B : List Cluster} {D : Sides} {X : Cells} {mode : Bool}
local notation "ℱ" => portionAt (T:=T) C (everyEdge d hx) hc hK

theorem channelsOf_spec (hc' : edgeVec n cs = c) (hx' : edgeVec n xs = x)
    (hb : Clusters d B) (hd : ReadsTree C D) (hm : Marked M en m P)
    (hf : ListsFamily (ofBands d hn) X) (hr : FirstRule (ofBands d hn))
    (hmode : Convention hn C (ℱ) r (mode,P.1) M.removals) :
    Routed hn C (ℱ) r (channelsOf ((((n,cs,xs),r.val),P,mode),X,B,D)) := by
  have hj := (identify_spec hb hd).originals hc' hx'
  exact setup_spec hj hf (fun A => (hm.removed A).symm) hmode hr

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.channelsOf_spec
#print axioms Reservations.Paper.Flex.channelsOf_time
