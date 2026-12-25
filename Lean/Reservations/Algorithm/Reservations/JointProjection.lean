import Reservations.JointFixed
import Reservations.PaymentSplit
import Reservations.PathMiddleExtension
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Transporting the fixed credit through the projection

The amount already charged against unfilled portions of the fixed labels goes
into the same middle-loss account as ordinary middle links. It is spent only
in the path row. The head table and the three modification offers are unchanged.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K : Finset (Label (n+1))}

theorem funded_projection (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (W : Realized L T)
    (links : CommonLinks L K) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Purchase.Offer.Diagram.OnFlows links tab z)
    (q : ℝ) (ext : q ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (H D₀ : ℝ) (best : TourAt c (3/2 + D₀ - totalScore W hc H))
    (Δ : ℝ) (extra : links.ledger.midLoss + Δ + atSites L W.fixedLabel ≤ links.ledger.fix)
    (paid : pricedBill hc links W credit tab q ≤ allowanceTotal W (optimalOffers W hc H D₀)+(b:ℝ)/t*Δ) :
    Nonempty (ProjectionBound.Local hc K W H D₀) := by
  let inc := optimalOffers W hc H D₀
  let s : Effective.Summary := ⟨0,pricedHeadBill hc L tab q,
    pathRoom hc links W credit + (b:ℝ)/t*Δ, allowanceTotal W inc,q⟩
  let a := { (s.charges x).items links with mid := links.ledger.midLoss + Δ }
  refine ⟨⟨Fin.last n,tab,a,credit,steps W hc inc,?_,funded W best
    (optimalOffers_modified W hn hc H D₀),steps_cover W hc inc,ext,?_,?_⟩⟩
  · intro z hz h
    exact ((buy z hz h).toLinks hc unit hz).priced hc unit ht
  · exact Effective.majorized hc s links tab credit
  · refine ⟨links.restrict hc,extra,?_,L.intervals,?_,?_⟩
    · dsimp only [a,s,Prices.items,Effective.Summary.charges,pathRoom]
      exact le_of_eq (by ring)
    · dsimp only [a,s,Prices.items,Effective.Summary.charges,pricedHeadBill]
      exact le_of_eq (by ring)
    · dsimp only [a,s,inc,Prices.items,Effective.Summary.charges]
      unfold pricedBill childRoom at paid
      linarith only [paid]

/-- Aggregate the two compensated rows and spend each credited contact once. -/
theorem projection_of_rows (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (W : Realized L T)
    (C : ChildTrees D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (buy : BuyOpen hc L ht C tab)
    (q : ℝ) (ext : q ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (H D₀ : ℝ) (best : TourAt c (3/2 + D₀ - totalScore W hc H))
    {E : Finset C.Edge} (hE : ∀ a ∈ E, CreditEdge C L a)
    {M : Finset (Fin (C.fullPrescription K).count)} (sep : MiddleSeparates C L (K:=K) M)
    {σ τ : ℝ}
    (path : PathRowOpen hc (((C.fullPrescription K).withMid M).links L hc ht) W credit σ)
    (head : HeadRowOpen hc tab L q τ)
    (pair : pairCharges hc L credit + σ + τ ≤
      allowanceTotal W (optimalOffers W hc H D₀) + chargedAmount C L E) :
    Nonempty (ProjectionBound.Local hc K W H D₀) := by
  refine funded_projection hn hc unit ht W _ tab credit (buy.withMid M)
    q ext H D₀ best _ (fixed_all C L hc ht W hE sep) ?_
  rw [pricedBill_rows,← charge_raw C L E]
  unfold PathRowOpen at path
  unfold HeadRowOpen at head
  linarith only [path,head,pair]

#print axioms projection_of_rows
end Reservations.Assembly
