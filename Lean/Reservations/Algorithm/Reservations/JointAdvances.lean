import Reservations.JointSweep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Collect the unused fixed-label credit, the full-list bonus and backed tour offers. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K : Finset (Label (n+1))}

def wholeFunds (W : Realized L T) (A : Additional) :=
  jointFunds W A + atSites L (fixedSurplus W)

theorem wholeFunds_eq (W : Realized L T) (A : Additional) :
    wholeFunds W A = (∑ i, spendable W i) + 13.51*A.split + 1.04*A.later + 2.70*A.spokes := by
  unfold wholeFunds jointFunds spendable atSites
  rw [sum_add_distrib]
  ring

theorem surplus_projection (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
    (links : CommonLinks L K) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Purchase.Offer.Diagram.OnFlows links tab z)
    (q : ℝ) (ext : q ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (A : Additional) (modif : let m := metricData hn hc hx unit ht
      Modified W hc (m.H D.u) (m.D D.u) A)
    (Δ : ℝ) (extra : links.ledger.midLoss + Δ + atSites L W.fixedLabel ≤ links.ledger.fix)
    (paid : pricedBill hc links W credit tab q ≤ wholeFunds W A+(b:ℝ)/t*Δ) :
    let m := metricData hn hc hx unit ht
    Nonempty (FundedSweep.Local hc K W (m.H D.u) (m.D D.u)) := by
  intro m
  let s : Effective.Summary := ⟨0,pricedHeadBill hc L tab q,
    pathRoom hc links W credit + (b:ℝ)/t*Δ, wholeFunds W A,q⟩
  let a := { (s.charges x).items links with mid := links.ledger.midLoss + Δ }
  refine ⟨⟨Fin.last n,tab,a,credit,improved W hc A,?_,improved_advances W hn hc unit ht hT modif,?_,ext,?_,?_⟩⟩
  · intro z hz h
    exact ((buy z hz h).toLinks hc unit hz).priced hc unit ht
  · change Coverage W hc (improved W hc A) (wholeFunds W A - atSites L (fixedSurplus W))
    rw [wholeFunds,add_sub_cancel_right]
    exact improved_coverage W hc A
  · exact Effective.majorized hc s links tab credit
  · refine ⟨links.restrict hc,extra,?_,L.intervals,?_,?_⟩
    · dsimp only [a,s,Prices.items,Effective.Summary.charges,pathRoom]
      exact le_of_eq (by ring)
    · dsimp only [a,s,Prices.items,Effective.Summary.charges,pricedHeadBill]
      exact le_of_eq (by ring)
    · dsimp only [a,s,Prices.items,Effective.Summary.charges]
      unfold pricedBill childRoom at paid
      linarith only [paid]

/-- Aggregate the two compensated rows and spend each credited contact once. -/
theorem surplus_rows (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
    (C : ChildTrees D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (buy : BuyOpen hc L ht C tab)
    (q : ℝ) (ext : q ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (A : Additional) (modif : let m := metricData hn hc hx unit ht
      Modified W hc (m.H D.u) (m.D D.u) A)
    {E : Finset C.Edge} (hE : ∀ a ∈ E, CreditEdge C L a)
    {M : Finset (Fin (C.fullPrescription K).count)} (sep : MiddleSeparates C L (K:=K) M)
    {σ τ : ℝ}
    (path : PathRowOpen hc (((C.fullPrescription K).withMid M).links L hc ht) W credit σ)
    (head : HeadRowOpen hc tab L q τ)
    (pair : pairCharges hc L credit + σ + τ ≤
      wholeFunds W A + chargedAmount C L E) :
    let m := metricData hn hc hx unit ht
    Nonempty (FundedSweep.Local hc K W (m.H D.u) (m.D D.u)) := by
  intro m
  refine surplus_projection hn hc unit ht hT W _ tab credit (buy.withMid M)
    q ext A modif _ (fixed_all C L hc ht W hE sep) ?_
  rw [pricedBill_rows,← charge_raw C L E]
  unfold PathRowOpen at path
  unfold HeadRowOpen at head
  linarith only [path,head,pair]

#print axioms surplus_rows
end Reservations.Assembly
