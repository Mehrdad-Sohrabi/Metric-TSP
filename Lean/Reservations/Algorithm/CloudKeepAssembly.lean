import CloudKeepIdentify
import CloudFlexSetup
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Static wall data from rational input and unpriced child-tree edges

The same materialized list supplies both tables. Incoming support
uses each unmodified portion and the live directions clear links
meeting the root before descending from each endpoint.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut HeadSite HeadSite.Access MetricTSP
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

abbrev Material := ((Vectors × ℕ) × (Marks × Bool)) × Cells × List Cluster × Sides

def assemble (p : Material) : List Record :=
  let v := p.1.1.1
  let n := v.1
  let r := p.1.1.2
  let P := p.1.2.1
  let K := (p.1.2.2,P.1)
  let B := p.2.2.1
  let J := paidLinks v (identify n B p.2.2.2)
  let U := setup n r K p.2.1 J
  entries (((n,r),P),amountsOf J,U) B

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {C : ChildTrees d} {M : d.Schedules hx}
    {r : Fin n} {en : Piece n → Prop} {m : Piece n → ℝ}
    {P : Marks} {T K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}
    {hn : 0 < n} {hc : IsMetric c}
    {cs xs : List ℚ} {B : List Cluster} {D : Sides} {X : Cells} {mode : Bool}

local notation "ℱ" => portionAt (T:=T) C (everyEdge d hx) hc hK

theorem assemble_spec (hc' : edgeVec n cs = c) (hx' : edgeVec n xs = x)
    (hb : Clusters d B) (hd : ReadsTree C D) (hm : Marked M en m P)
    (hf : ListsFamily (ofBands d hn) X) (hr : FirstRule (ofBands d hn))
    (hmode : Convention hn C (ℱ) r (mode,P.1) M.removals) :
    Records hn C (ℱ) r (offered C M r en m)
      (assemble ((((n,cs,xs),r.val),P,mode),X,B,D)) := by
  have hj := (identify_spec hb hd).originals hc' hx'
  exact entries_spec (setup_spec hj hf (fun A => (hm.removed A).symm) hmode hr) hm hj.volumes hb

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.assemble_spec
