import Reservations.CloudAchievedLink
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Final comparison for any normalized price that the selection
procedure attains. The price enters both the individual rows and the
weighted sum. This implication is independent of any optimal-tour oracle. -/
noncomputable section
namespace Reservations.Assembly
open Reservations.Review Reservations.Grid.Achieved
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {T K : Finset (Label (n+1))}

theorem achieved_price (β : ℝ) (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (W : Realized L T)
    (C : ChildTrees D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (q : ℝ) (ext : q ≤ 3/2-β+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    {E : Finset C.Edge} (hE : ∀ a ∈ E, CreditEdge C L a)
    {M : Finset (Fin (C.fullPrescription K).count)} (sep : MiddleSeparates C L (K:=K) M)
    {σ τ : ℝ}
    (path : let links := ((C.fullPrescription K).withMid M).links L hc ht
      links.path ≤ pathAt hc links W credit β + σ)
    (head : headAt hc L tab q β ≤ τ)
    (cover : let links := ((C.fullPrescription K).withMid M).links L hc ht
      β ≤ meanBudget (links.ledger.F+(gamma:ℝ)*tab.average -
        (b:ℝ)/t*(mergeGap c x K D.u + links.ledger.fix)) + (debit:ℝ))
    (pair : let g := metricData hn hc hx unit ht
      pairCharges hc L credit + σ + τ ≤ (∑ i, spendable W i) +
        (sharedAllowance W hc (g.H D.u) (g.D D.u) (β) +
          finalRoom (g.H D.u) (g.D D.u) (g.residual D.u) (β)) + chargedAmount C L E) :
    β < uniform := by
  by_contra! low
  let g := metricData hn hc hx unit ht
  let links := ((C.fullPrescription K).withMid M).links L hc ht
  let δ := finalRoom (g.H D.u) (g.D D.u) (g.residual D.u) (β)
  let cash := (∑ i, spendable W i) +
    (sharedAllowance W hc (g.H D.u) (g.D D.u) (β) + δ)
  let Δ := ∑ a ∈ E, rawCredit C a
  let headPrice := headAt hc L tab q β
  let pathPrice := pathAt hc links W credit β - links.path
  have paid : pairCharges hc L credit + headPrice - pathPrice ≤ cash + (b:ℝ)/t*Δ := by
    have eq := charge_raw C L E
    dsimp only [cash,Δ,links,δ,g,headPrice,pathPrice]
    dsimp only at pair path
    linarith only [path,head,pair,eq]
  let s : Effective.Summary := ⟨0,headPrice,pathPrice + (b:ℝ)/t*Δ,cash,q⟩
  let a := { (s.charges x).items links with mid := links.ledger.midLoss + Δ }
  let inc := tourGains W hc (g.H D.u) (g.D D.u) (β)
  have cov : Coverage W hc inc (cash - atSites L (fixedSurplus W) - δ) := by
    have id : cash - atSites L (fixedSurplus W) - δ =
        (∑ i, localFunds W i) + sharedAllowance W hc (g.H D.u) (g.D D.u) (β) := by
      unfold cash spendable atSites
      rw [sum_add_distrib]
      ring
    rw [id]
    exact shared_coverage W hc _ _ _
  have comp : PriceSummary β hc K W (Fin.last n) a credit tab := by
    refine ⟨links.restrict hc,fixed_all C L hc ht W hE sep,?_,L.intervals,?_,?_⟩
    · dsimp only [a,s,Prices.items,Effective.Summary.charges,pathPrice,pathAt]
      exact le_of_eq (by ring)
    · dsimp only [a,s,Prices.items,Effective.Summary.charges,headPrice,headAt]
      exact le_of_eq (by ring)
    · dsimp only [a,s,Prices.items,Effective.Summary.charges]
      unfold pairCharges childRoom at paid
      linarith only [paid]

  obtain ⟨raw⟩ := machine_collection W β hn hc unit ht (Fin.last n)
    (a.charges L (Fin.last n) credit tab) _ δ cov ext
    (Effective.majorized hc s links tab credit) comp.comparisons
  have grid := (allocate hc hx (shift_ok D) (Fin.last n) L.removals).budget hn hc hx unit ht
  exact at_target low grid raw cover

end Reservations.Assembly
#print axioms Reservations.Assembly.achieved_price
