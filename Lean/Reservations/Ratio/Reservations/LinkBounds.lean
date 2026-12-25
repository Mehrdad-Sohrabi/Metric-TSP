import Reservations.Reduced
import Reservations.PathCandidates
import Reservations.CommonLinks

/-! # The path, head and attachment inequalities still needed on a concrete schedule -/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)}

structure Prices (n : ℕ) where
  shared : ℝ
  headSites : ℝ
  pathSaving : ℝ
  pairSaving : ℝ
  qExt : ℝ
  pathChildren : Finset (Fin n) → ℝ
  headChildren : Finset (Fin n) → ℝ
  spokeChildren : Finset (Fin n) → ℝ

def Prices.items (a : Prices n) (links : CommonLinks L K₀) : Items n where
  common := links.ledger.F
  path := links.path
  fix := links.ledger.fix
  mid := links.ledger.midLoss
  QOX := L.QO + L.QX
  shared := a.shared
  acomp := L.candidateFee
  tau := L.tauBill
  headSites := a.headSites
  pathSaving := a.pathSaving
  pairSaving := a.pairSaving
  qExt := a.qExt
  pathChildren := a.pathChildren
  headChildren := a.headChildren
  spokeChildren := a.spokeChildren

structure Bounds (hc : IsMetric c) (links : CommonLinks L K₀) (W : Realized L T)
    (r : Fin n) (a : Prices n) (credit : D.Region → Bands.Region.Step n → ℝ)
    (tab : Retention.Table) : Prop where
  path : (links.path) ≤
    (Collection.invV:ℝ)*(3/2-tourOpt c) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*(links.ledger.midLoss)
    + (d:ℝ)*(L.missing) - (R:ℝ)*(L.counts r credit) + (cQ:ℝ)*(L.QO + L.QX)
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c r)
    + atSites L (pathCharge W) - a.pathSaving + bill hc D.u L.removals a.pathChildren
    + (R:ℝ)*a.shared
  head : (gamma:ℝ)*(tab.average) + (R:ℝ)*a.shared + (cQ:ℝ)*(L.candidateFee) ≤
    (mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c r) +
    (extCost:ℝ)*a.qExt + (poleCost:ℝ)*(3/2-tourOpt c+precision) +
    (Ggap:ℝ)*skippedExcess hc x D.u + bill hc D.u L.removals a.headChildren + a.headSites
  pay : (cQ:ℝ)*(L.tauBill) + a.headSites ≤ atSites L (allowance L) + (supply L r credit) +
    a.pathSaving + a.pairSaving + bill hc D.u L.removals a.spokeChildren

theorem Bounds.reduced {hc : IsMetric c} {W : Realized L T} {r : Fin n}
    {a : Prices n} {links : CommonLinks L K₀}
    {credit : D.Region → Bands.Region.Step n → ℝ} {tab : Retention.Table}
    (h : Bounds hc links W r a credit tab) :
    Reduced hc K₀ W r (a.items links) credit tab :=
  ⟨links.restrict hc,links.ledger.fixed W hc,h.path,L.intervals,h.head,h.pay⟩

end Reservations.Grid
