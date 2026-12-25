import Reservations.JointAdvances
import Reservations.RegionalCreditTarget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Assemble the two compensated rows with all five pair comparisons
evaluated at the same price. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {T K : Finset (Label (n+1))}

theorem shared_rows (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (W : Realized L T)
    (low : uniform ≤ tourOpt c)
    (full : TourAt c (3/2+(metricData hn hc hx unit ht).D D.u-
      (u:ℝ)*(metricData hn hc hx unit ht).H D.u-∑ i, W.gain i))
    (skip : TourAt c (3/2+(metricData hn hc hx unit ht).D D.u-
      (u:ℝ)*(metricData hn hc hx unit ht).H D.u-∑ i, max 0 (W.gain i)))
    (C : ChildTrees D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (buy : BuyOpen hc L ht C tab)
    (q : ℝ) (ext : q ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    {E : Finset C.Edge} (hE : ∀ a ∈ E, CreditEdge C L a)
    {M : Finset (Fin (C.fullPrescription K).count)} (sep : MiddleSeparates C L (K:=K) M)
    {σ τ : ℝ}
    (path : PathRowOpen hc (((C.fullPrescription K).withMid M).links L hc ht) W credit σ)
    (head : HeadRowOpen hc tab L q τ)
    (pair : let g := metricData hn hc hx unit ht
      pairCharges hc L credit + σ + τ ≤ (∑ i, spendable W i) +
        (sharedAllowance W hc (g.H D.u) (g.D D.u) (tourOpt c) +
          finalRoom (g.H D.u) (g.D D.u) (g.residual D.u) (tourOpt c)) + chargedAmount C L E) :
    False := by
  let g := metricData hn hc hx unit ht
  let links := ((C.fullPrescription K).withMid M).links L hc ht
  let δ := finalRoom (g.H D.u) (g.D D.u) (g.residual D.u) (tourOpt c)
  let cash := (∑ i, spendable W i) +
    (sharedAllowance W hc (g.H D.u) (g.D D.u) (tourOpt c) + δ)
  let Δ := ∑ a ∈ E, rawCredit C a
  have paid : pricedBill hc links W credit tab q ≤ cash + (b:ℝ)/t*Δ := by
    rw [pricedBill_rows]
    have eq := charge_raw C L E
    unfold PathRowOpen at path
    unfold HeadRowOpen at head
    dsimp only [cash,Δ,links,δ,g]
    dsimp only at pair
    linarith only [path,head,pair,eq]
  let s : Effective.Summary := ⟨0,pricedHeadBill hc L tab q,
    pathRoom hc links W credit + (b:ℝ)/t*Δ,cash,q⟩
  let a := { (s.charges x).items links with mid := links.ledger.midLoss + Δ }
  let inc := tourGains W hc (g.H D.u) (g.D D.u) (tourOpt c)
  have cov : Coverage W hc inc (cash - atSites L (fixedSurplus W) - δ) := by
    have id : cash - atSites L (fixedSurplus W) - δ =
        (∑ i, localFunds W i) + sharedAllowance W hc (g.H D.u) (g.D D.u) (tourOpt c) := by
      unfold cash spendable atSites
      rw [sum_add_distrib]
      ring
    rw [id]
    exact shared_coverage W hc _ _ _
  have comp : Reduced hc K W (Fin.last n) a credit tab := by
    refine ⟨links.restrict hc,fixed_all C L hc ht W hE sep,?_,L.intervals,?_,?_⟩
    · dsimp only [a,s,Prices.items,Effective.Summary.charges,pathRoom]
      exact le_of_eq (by ring)
    · dsimp only [a,s,Prices.items,Effective.Summary.charges,pricedHeadBill]
      exact le_of_eq (by ring)
    · dsimp only [a,s,Prices.items,Effective.Summary.charges]
      unfold pricedBill childRoom at paid
      linarith only [paid]

  obtain ⟨raw⟩ := collect_less W hn hc unit ht (Fin.last n)
    (a.charges L (Fin.last n) credit tab) inc _ δ full skip
    (tour_advances W hc _ _ _ (optimal_tour hn)) cov ext
    (Effective.majorized hc s links tab credit) comp.comparisons
  have grid := (allocate hc hx (shift_ok D) (Fin.last n) L.removals).budget hn hc hx unit ht
  refine at_target low grid raw ?_
  let gap := mergeGap c x K D.u
  let F := Retention.net a.common gap a.fix tab.value
  obtain ⟨hi,he⟩ := tab.price a.common gap a.fix
  have bought : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Nonempty (SignedCoverInput c (Retention.term F z)) := by
    intro z hz h
    exact (((buy.withMid M z hz h).toLinks hc unit hz).priced hc unit ht).buy hc ⟨hz.1.le,hz.2.le⟩
  have price := Retention.signed_price_mean hn hc tab.cuts hi
    (fun _ _ h => tab.price_cont a.common gap a.fix h) bought
  rw [he] at price
  exact price

end Reservations.Assembly
#print axioms Reservations.Assembly.shared_rows
