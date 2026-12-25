import Reservations.PairSlopes
import Reservations.Combine

/-!
# What additional pair savings are still required?

The five comparison procedures may make different decisions. The full
and skipping tours already provide a baseline for all five. Each positive
increment has to be backed by a tour. Negative increments and zero increments
are discharged by the baseline. The account retains any unused premium.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T : Finset (Label n)} (W : Realized L T)

def enhanced (H : ℝ) (inc : PairBudget.Gains) : PairBudget.Gains :=
  let g := baseline W H
  ⟨g.skip+inc.skip,g.full+inc.full,g.split+inc.split,g.later+inc.later,g.spokes+inc.spokes⟩

theorem enhanced_sum (H : ℝ) (inc : PairBudget.Gains) :
    (enhanced W H inc).sum = (baseline W H).sum + inc.sum := by
  unfold enhanced PairBudget.Gains.sum
  dsimp only
  ring

def liftCost (c : Vec n) (bound base inc : ℝ) := 0 < inc → TourAt c (bound-(base+inc))

theorem lift_of_base {bound base inc : ℝ} (t : TourAt c (bound-base))
    (h : liftCost c bound base inc) : TourAt c (bound-(base+inc)) := by
  rcases lt_or_ge 0 inc with e|e
  · exact h e
  exact t.mono (by linarith only [e])

def Advances (H D₀ : ℝ) (inc : PairBudget.Gains) :=
  let g := baseline W H
  let B₀ := 3/2 + D₀
  liftCost c B₀ g.skip inc.skip ∧ liftCost c B₀ g.full inc.full ∧
  liftCost c B₀ g.split inc.split ∧ liftCost c B₀ g.later inc.later ∧
  liftCost c B₀ g.spokes inc.spokes

theorem enhanced_tours {H D₀ : ℝ} {inc : PairBudget.Gains}
    (full : TourAt c (3/2+D₀-(u:ℝ)*H-∑ i, W.gain i))
    (skip : TourAt c (3/2+D₀-(u:ℝ)*H-∑ i, max 0 (W.gain i)))
    (adv : Advances W H D₀ inc) :
    let g := enhanced W H inc
    ∀ a ∈ [g.skip,g.full,g.split,g.later,g.spokes], TourAt c (3/2+D₀-a) := by
  intro g a ha
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := adv
  rw [sub_sub] at full skip
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact lift_of_base skip h₁
  · exact lift_of_base full h₂
  · exact lift_of_base full h₃
  · exact lift_of_base full h₄
  · exact lift_of_base full h₅

/-- The two base tours already pay for the scores, the fixed credit, and
the common clipping defect. The right side is restricted to the incremental
improvements and the unused part of the low and medium premiums. -/
def Coverage (hc : IsMetric c) (inc : PairBudget.Gains) (extra : ℝ) :=
  extra + (P:ℝ)*ds*skippedExcess hc x D.u/2 +
    PairBudget.M*(Icap hc x D.u-(ds:ℝ)*Ucap hc x D.u)/2 - PairBudget.fee*Nsites L ≤
    inc.sum + atSites L (retained W)

theorem enhanced_credit (hc : IsMetric c) {inc : PairBudget.Gains} {extra : ℝ} (H : ℝ)
    (haveCost : Coverage W hc inc extra) :
    netNeed W extra + PairBudget.recovered H (skippedExcess hc x D.u)
      (Icap hc x D.u) (Ucap hc x D.u) (Nsites L) ≤ (enhanced W H inc).sum := by
  rw [enhanced_sum,netNeed,PairBudget.recovered]
  unfold Coverage at haveCost
  linear_combination haveCost + base_credit W H

theorem assemble (hn : 3 ≤ n) (hc : IsMetric c)
    (unit : lpCost c x = 1) {K₀ : Finset (Label n)} (ht : IsKruskal (-c) K₀)
    (r : Fin n) (a : Charges n) (inc : PairBudget.Gains) (F : ℝ)
    (full : TourAt c (3/2+(metricData hn hc hx unit ht).D D.u-
      (u:ℝ)*(metricData hn hc hx unit ht).H D.u-∑ i, W.gain i))
    (skip : TourAt c (3/2+(metricData hn hc hx unit ht).D D.u-
      (u:ℝ)*(metricData hn hc hx unit ht).H D.u-∑ i, max 0 (W.gain i)))
    (adv : Advances W ((metricData hn hc hx unit ht).H D.u)
      ((metricData hn hc hx unit ht).D D.u) inc)
    (cov : Coverage W hc inc a.pairSaving)
    (ext : a.qExt ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (maj : ∀ U ∈ active hc D.u L.removals, Envelope.Majorized (excess x U) (adjusted x a.amount U))
    (comp : Comparisons hc K₀ W r a F) :
    let m := metricData hn hc hx unit ht
    Nonempty (Collection.Raw (weights hc hx (shift_ok D) r L.removals) (3/2-tourOpt c)
      (m.H D.u) (m.D D.u) (m.residual D.u) F) :=
  collect hn hc hx unit ht (shift_ok D) r L.removals a.amount a.qExt (Nsites L)
    (netNeed W a.pairSaving) F (enhanced W _ inc) (enhanced_tours W full skip adv)
    (enhanced_credit W hc _ cov) ext maj (combine comp)

end Reservations.Grid
