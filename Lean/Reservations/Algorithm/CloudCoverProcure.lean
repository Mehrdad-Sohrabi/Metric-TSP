import CloudCoverChainTime
import CloudCoverOpposite
import CloudCoverDeliveryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial purchase for a retained threshold, starting with the
enumerated geometric records, original prices, and split menu. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover
open SmallCut Flex MetricTSP Paths.Graphic
set_option maxHeartbeats 2150000
set_option maxRecDepth 9300

abbrev Shop := FeedInput × List Proposal

def catalog (q : FeedInput) : MarketData × Sides :=
  let n := q.1.1.1.1.1
  let r := q.1.1.1.1.2
  let K := q.1.1.1.2
  let cards := feed q
  ((((n,q.2.1),r),K,cards.2),cards.1)

def shop (solve : Solver) (q : Shop) : Display :=
  let ans := catalog q.1
  procure solve (ans.1,ans.2,q.2)

section
open Turing Turing.MultiTapeTM ComputableInPolyTime
abbrev shopEnc := encPair feedEnc (encList proposalEnc)
abbrev catalogEnc := encPair ordinaryInputEnc rowsOfSides
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  feed procure

theorem catalog_time : ComputableInPolyTime catalog feedEnc catalogEnc := by
  have geo := (fst paidInputCode (encPair ratListEnc (encList pairEnc))).fst'.fst'
  have prices := (snd paidInputCode (encPair ratListEnc (encList pairEnc))).fst'
  have mat := geo.fst'.fst'.prod prices
  exact ((mat.prod geo.fst'.snd').prod (geo.snd'.prod feed_time.snd')).prod feed_time.fst'

attribute [local irreducible] catalog

theorem shop_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (shop solve) shopEnc ledgerEnc := by
  have a := catalog_time.comp (fst feedEnc (encList proposalEnc))
  exact (procure_time h).comp (a.fst'.prod (a.snd'.prod (snd feedEnc (encList proposalEnc))))

end

noncomputable section
open scoped Classical
variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
    {T T₀ : Finset (Label n)} {hx : x ∈ subtourLP n}
    {hn : 0 < n} {C : ChildTrees d}
    {por : Fin (Fintype.card C.Edge + (zeroEdges (realCost c) T).card) → Label n → ℝ}
    {r : Fin n} {K : Flex.Cells} {cs : List ℚ} {es : Edges} {U : List Route}
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    {budget : ℝ}
local notation "H" => chainHeads hn (keep:=keep) (htop:=htop) (hsingle:=hsingle) C por
local notation "R" => Ret d hn keep htop hsingle
local notation "Z" => zeroEdges (realCost c) T
local notation "Q" => (((((n,r.val),K),cs),U),table c,es)

theorem shop_spec {solve : Solver} (hs : Exact solve)
    (ht : IsKruskal (-realCost c) T) (h : Represents es T.val)
    (hk : ListsFamily R K) (hu : Routed hn C por r U)
    (hc : edgeVec n cs = realCost c) (tie : FirstMinimum d)
    (hm : IsMetric (realCost c)) (h₀ : IsKruskal (-realCost c) T₀) (L : d.Schedules hx)
    (hn₂ : 2 ≤ n) :
    let heads := H ht r
    let labels := fullLabels d C (T:=T)
    let F := offer r heads labels
    let hs' := chainHeads_spec hn (htop:=htop) (hsingle:=hsingle) C por ht r
    let D := diagramWith hn r labels hs' hn₂ ht hm
    let S := testsWith hn r labels hs' hn₂ ht hm
    let least := ((C.fullPrescription T).links L hm h₀).least
    ∃ a, Channels heads (feed Q).2 a ∧
      (∀ i, members n ((backHeads Q).getD (a i).val []) = ((heads i.1).head (!i.2)).val) ∧
      ∀ {A J : Type} [Fintype A] [Fintype J] {W : List Proposal} (Y : A → Placed D) (X : J → Special D),
        Proposals Y (fun i => (a i).val) (nodeNumbers hk).id W →
        (∀ j, ∃ k, (Y k).wall = X j) →
        Supported (F.withAux (fun j => (X j).col (realCost c))) (R).cells S (realCost c)
          (budget - (2-3*p)*(∑ i, realCost c (least i))) →
        Delivery (F.withAux (fun k => (Y k).col (realCost c))) S (realCost c)
          (fun i => (a i).val) least budget (shop solve (Q,W)) := by
  have hh := (feed_spec ht h hk hu hc tie).1
  obtain ⟨a,ha,back⟩ := feed_back_spec ht h hk hu hc tie
  refine ⟨a,ha,back,?_⟩
  intro A J instA instJ W Y X wit covered paid
  have hs' := chainHeads_spec hn (htop:=htop) (hsingle:=hsingle) C por ht r
  exact delivery_spec hs hk hh rfl ha (complete_labels hn C por ht r)
    hm (all_with hn r _ hs' hn₂ ht hm) (good_gen hn r L hm h₀ ht)
    (C.full_off L hm ht h₀) (spanning_gen hn r _ L hm h₀ hs' ht)
    wit X covered paid

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.shop_spec
#print axioms Reservations.Paper.DirectedLP.shop_time
