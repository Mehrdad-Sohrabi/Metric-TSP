import Reservations.RegionalCost
import Reservations.Thresholds

/-! # Charges after deriving incidence and the clock mean -/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)}

structure Items (n : ℕ) where
  common : ℝ
  path : ℝ
  fix : ℝ
  mid : ℝ
  QOX : ℝ
  shared : ℝ
  acomp : ℝ
  tau : ℝ
  headSites : ℝ
  pathSaving : ℝ
  pairSaving : ℝ
  qExt : ℝ
  pathChildren : Finset (Fin n) → ℝ
  headChildren : Finset (Fin n) → ℝ
  spokeChildren : Finset (Fin n) → ℝ

def Items.charges (a : Items n) (L : D.Schedules hx) (r : Fin n)
    (credit : D.Region → Bands.Region.Step n → ℝ) (tab : Retention.Table) : Charges n where
  common := a.common
  path := a.path
  clock := tab.average
  fix := a.fix
  mid := a.mid
  deficit := L.missing
  comp := L.counts r credit
  QOX := a.QOX
  flow := L.exterior
  plus := L.unpriced
  shared := a.shared
  acomp := a.acomp
  tau := a.tau
  headSites := a.headSites
  supply := supply L r credit
  pathSaving := a.pathSaving
  pairSaving := a.pairSaving
  qExt := a.qExt
  pathChildren := a.pathChildren
  headChildren := a.headChildren
  spokeChildren := a.spokeChildren

structure Reduced (hc : IsMetric c) (K₀ : Finset (Label n)) (W : Realized L T)
    (r : Fin n) (a : Items n) (credit : D.Region → Bands.Region.Step n → ℝ)
    (tab : Retention.Table) : Prop where
  restrict : a.common ≤ a.path+missingMass c x D.u/2
  fixed : a.mid + atSites L W.fixedLabel ≤ a.fix
  path : a.path ≤
    (Collection.invV:ℝ)*(3/2-tourOpt c) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*a.mid
    + (d:ℝ)*(L.missing) - (R:ℝ)*(L.counts r credit) + (cQ:ℝ)*a.QOX
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c r)
    + atSites L (pathCharge W) - a.pathSaving + bill hc D.u L.removals a.pathChildren
    + (R:ℝ)*a.shared
  intervals : a.QOX ≤ a.acomp+(L.unpriced)+a.tau
  head : (gamma:ℝ)*(tab.average) + (R:ℝ)*a.shared + (cQ:ℝ)*a.acomp ≤
    (mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c r) +
    (extCost:ℝ)*a.qExt + (poleCost:ℝ)*(3/2-tourOpt c+precision) +
    (Ggap:ℝ)*skippedExcess hc x D.u + bill hc D.u L.removals a.headChildren + a.headSites
  pay : (cQ:ℝ)*a.tau + a.headSites ≤ atSites L (allowance L) + (supply L r credit) +
    a.pathSaving + a.pairSaving + bill hc D.u L.removals a.spokeChildren

theorem Reduced.comparisons {hc : IsMetric c} {W : Realized L T} {r : Fin n}
    {a : Items n} {credit : D.Region → Bands.Region.Step n → ℝ} {tab : Retention.Table}
    (h : Reduced hc K₀ W r a credit tab) :
    Comparisons hc K₀ W r (a.charges L r credit tab)
      (a.common+(gamma:ℝ)*tab.average-((b:ℝ)/t)*(mergeGap c x K₀ D.u+a.fix)) :=
  ⟨le_rfl,h.restrict,h.fixed,h.path,h.intervals,incidence_price L r credit hc,h.head,h.pay⟩

end Reservations.Grid
