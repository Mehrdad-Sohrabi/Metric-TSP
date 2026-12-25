import Reservations.CloudAchievedGrid
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Final collection at an achieved normalized price. The five gains enter
only through their weighted sum. This version needs neither a separate
optimality inequality nor a solver for optimal tours. -/
noncomputable section
namespace Reservations.Grid.Achieved
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 4900000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)}
variable (β : ℝ)

structure PriceRows (hc : IsMetric c) (K₀ : Finset (Label n)) (W : Realized L T)
    (r : Fin n) (a : Charges n) (F : ℝ) : Prop where
  mean : F ≤ a.common+(gamma:ℝ)*a.clock-(b:ℝ)/t*(mergeGap c x K₀ D.u+a.fix)
  restrict : a.common ≤ a.path+missingMass c x D.u/2
  fixed : a.mid + atSites L W.fixedLabel ≤ a.fix
  path : a.path ≤
    (Collection.invV:ℝ)*(3/2-β) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*a.mid
    + (d:ℝ)*a.deficit - (R:ℝ)*a.comp + (cQ:ℝ)*a.QOX
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c r)
    + atSites L (pathCharge W) - a.pathSaving + bill hc D.u L.removals a.pathChildren
    + (R:ℝ)*a.shared
  intervals : a.QOX ≤ a.acomp+a.plus+a.tau
  incidence : (d:ℝ)*a.deficit + (mu:ℝ)*gamma*a.flow - (R:ℝ)*a.comp +
      (a.supply+atSites L (outsideCharge L)) + (cQ:ℝ)*a.plus ≤
    (d:ℝ)*regionCost hc x r D.u + ((d:ℝ)+Column.share+max (cQ:ℝ) 2.6)*missingMass c x D.u
      + (d:ℝ)*atSites L (Hsite L)
  head : (gamma:ℝ)*a.clock + (R:ℝ)*a.shared + (cQ:ℝ)*a.acomp ≤
    (mu:ℝ)*gamma*a.flow + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c r) +
    (extCost:ℝ)*a.qExt + (poleCost:ℝ)*(3/2-β+precision) +
    (Ggap:ℝ)*skippedExcess hc x D.u + bill hc D.u L.removals a.headChildren + a.headSites
  pay : (cQ:ℝ)*a.tau + a.headSites ≤ atSites L (allowance L) + a.supply +
    a.pathSaving + a.pairSaving + bill hc D.u L.removals a.spokeChildren

theorem aggregate {hc : IsMetric c} {W : Realized L T} {r : Fin n} {a : Charges n} {F : ℝ}
    (h : PriceRows β hc K₀ W r a F) :
    Prepaid β hc x K₀ D.u r L.removals a.amount a.qExt (Nsites L) (netNeed W (a.pairSaving - atSites L (fixedSurplus W))) F := by
  have gap : (Collection.gapMultiplier:ℝ) = (Collection.invV:ℝ)+(b:ℝ)/t := by
    simp [Collection.gapMultiplier,Collection.invV]
  have miss : (Collection.miss:ℝ) =
      (d:ℝ)+(1+(R:ℝ))/2+Column.share+max (cQ:ℝ) 2.6+gamma := by
    unfold Collection.miss
    push_cast
    norm_num
  have rt : (Collection.rootCharge:ℝ) = (k:ℝ)+sig+2*((cQ:ℝ)+gamma) := by
    simp [Collection.rootCharge]
  have bt : 0 ≤ (b:ℝ)/t := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ b/t)
  have cq : 0 ≤ (cQ:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ)
  have ga : 0 ≤ (gamma:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ gamma)
  unfold Prepaid
  dsimp only
  rw [bill_add,gap,miss,rt,netNeed]
  linear_combination h.mean + h.restrict + (mul_le_mul_of_nonneg_left h.fixed bt) +
    h.path + (mul_le_mul_of_nonneg_left h.intervals cq) + h.incidence + h.head + h.pay +
    fixed_sum_full W hc + (mul_nonneg ga (missing_nn hc hx D))

structure PriceSummary (hc : IsMetric c) (K₀ : Finset (Label n)) (W : Realized L T)
    (r : Fin n) (a : Items n) (credit : D.Region → Bands.Region.Step n → ℝ)
    (tab : Retention.Table) : Prop where
  restrict : a.common ≤ a.path+missingMass c x D.u/2
  fixed : a.mid + atSites L W.fixedLabel ≤ a.fix
  path : a.path ≤
    (Collection.invV:ℝ)*(3/2-β) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*a.mid
    + (d:ℝ)*(L.missing) - (R:ℝ)*(L.counts r credit) + (cQ:ℝ)*a.QOX
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c r)
    + atSites L (pathCharge W) - a.pathSaving + bill hc D.u L.removals a.pathChildren
    + (R:ℝ)*a.shared
  intervals : a.QOX ≤ a.acomp+(L.unpriced)+a.tau
  head : (gamma:ℝ)*(tab.average) + (R:ℝ)*a.shared + (cQ:ℝ)*a.acomp ≤
    (mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c r) +
    (extCost:ℝ)*a.qExt + (poleCost:ℝ)*(3/2-β+precision) +
    (Ggap:ℝ)*skippedExcess hc x D.u + bill hc D.u L.removals a.headChildren + a.headSites
  pay : (cQ:ℝ)*a.tau + a.headSites ≤ atSites L (allowance L) + (supply L r credit) +
    a.pathSaving + a.pairSaving + bill hc D.u L.removals a.spokeChildren

theorem PriceSummary.comparisons {hc : IsMetric c} {W : Realized L T} {r : Fin n}
    {a : Items n} {credit : D.Region → Bands.Region.Step n → ℝ} {tab : Retention.Table}
    (h : PriceSummary β hc K₀ W r a credit tab) :
    PriceRows β hc K₀ W r (a.charges L r credit tab)
      (a.common+(gamma:ℝ)*tab.average-((b:ℝ)/t)*(mergeGap c x K₀ D.u+a.fix)) :=
  ⟨le_rfl,h.restrict,h.fixed,h.path,h.intervals,incidence_price L r credit hc,h.head,h.pay⟩

end Reservations.Grid.Achieved
#print axioms Reservations.Grid.Achieved.PriceSummary.comparisons
