import Reservations.HighSpokes
import Reservations.JointProjection
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Keeping the full credit of a fixed label

The local fixed-label inequality can be kept at equality by charging
its surplus to the left-hand side. This gives the extra allowance at
the same site's actual shift price. At collection, only the residual
after subtracting this credit is charged to the comparison tours.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 4500000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)} (W : Realized L T)

theorem fixed_local_full (i : Fin L.m) :
    pathCharge W i + (d:ℝ)*Hsite L i + allowance L i - outsideCharge L i -
        (b:ℝ)/t*W.fixedLabel i + fixedSurplus W i ≤
      (Br:ℝ)*L.excess i + L.payment i + W.credit i +
        (A:ℝ)*min (L.excess i) (hp:ℝ) - PairBudget.fee := by
  rw [Hsite_eq]
  unfold pathCharge allowance fixedSurplus outsideCharge
  dsimp only
  exact le_of_eq (by ring)


theorem fixed_sum_full (hc : IsMetric c) :
    atSites L (pathCharge W) + (d:ℝ)*atSites L (Hsite L) + atSites L (allowance L)
        - atSites L (outsideCharge L) - (b:ℝ)/t*atSites L W.fixedLabel + atSites L (fixedSurplus W) ≤
      (Br:ℝ)*group hc x D.u L.removals 4 + atSites L L.payment + atSites L W.credit
        + (A:ℝ)*removedCap hc x D.u L.removals - PairBudget.fee*Nsites L := by
  rw [L.removal_total hc]
  have hA : 0 ≤ (A:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ A)
  apply le_trans _ (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.cap_credit hc) hA)) le_rfl)
  unfold atSites Nsites
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (fixed_local_full W i) (D.positive (L.site i).level).le
  change L.price i * _ ≤ L.price i * _ at h
  linear_combination h

theorem combine_full {hc : IsMetric c} {W : Realized L T} {r : Fin n} {a : Charges n} {F : ℝ}
    (h : Comparisons hc K₀ W r a F) :
    Before hc x K₀ D.u r L.removals a.amount a.qExt (Nsites L) (netNeed W (a.pairSaving - atSites L (fixedSurplus W))) F := by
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
  unfold Before
  dsimp only
  rw [bill_add,gap,miss,rt,netNeed]
  linear_combination h.mean + h.restrict + (mul_le_mul_of_nonneg_left h.fixed bt) +
    h.path + (mul_le_mul_of_nonneg_left h.intervals cq) + h.incidence + h.head + h.pay +
    fixed_sum_full W hc + (mul_nonneg ga (missing_nn hc hx D))

theorem assemble_full (hn : 3 ≤ n) (hc : IsMetric c)
    (unit : lpCost c x = 1) {K₀ : Finset (Label n)} (ht : IsKruskal (-c) K₀)
    (r : Fin n) (a : Charges n) (inc : PairBudget.Gains) (F : ℝ)
    (full : TourAt c (3/2+(metricData hn hc hx unit ht).D D.u-
      (u:ℝ)*(metricData hn hc hx unit ht).H D.u-∑ i, W.gain i))
    (skip : TourAt c (3/2+(metricData hn hc hx unit ht).D D.u-
      (u:ℝ)*(metricData hn hc hx unit ht).H D.u-∑ i, max 0 (W.gain i)))
    (adv : Advances W ((metricData hn hc hx unit ht).H D.u)
      ((metricData hn hc hx unit ht).D D.u) inc)
    (cov : Coverage W hc inc (a.pairSaving - atSites L (fixedSurplus W)))
    (ext : a.qExt ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (maj : ∀ U ∈ active hc D.u L.removals, Envelope.Majorized (excess x U) (adjusted x a.amount U))
    (comp : Comparisons hc K₀ W r a F) :
    let m := metricData hn hc hx unit ht
    Nonempty (Collection.Raw (weights hc hx (shift_ok D) r L.removals) (3/2-tourOpt c)
      (m.H D.u) (m.D D.u) (m.residual D.u) F) :=
  collect hn hc hx unit ht (shift_ok D) r L.removals a.amount a.qExt (Nsites L)
    (netNeed W (a.pairSaving - atSites L (fixedSurplus W))) F (enhanced W _ inc) (enhanced_tours W full skip adv)
    (enhanced_credit W hc _ cov) ext maj (combine_full comp)

end Reservations.Grid

#print axioms Reservations.Grid.assemble_full
