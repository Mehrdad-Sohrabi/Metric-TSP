import Reservations.SiteTodaySelect
import Reservations.JointBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The same three-tour payment after quotient reattachment (§§11–12)

The only cost of the two modifications to the ordinary tour used here
is the corresponding quote net. The third modification can be the one
selected by the physical finite average, with a documented charge and
released amount. There is no extra payment for a changed label.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} (rx : RationalData x)
  {T K : Labels (n+1)} (W : Realized L T)
  (hc : IsMetric c) (H d₀ : ℝ) (S R : ConnectorQuote c x)

structure Receipt (H d₀ : ℝ) where
  charge : ℝ
  released : ℝ
  tour : TourAt c (3/2 + d₀ - (baseline W H).full -
    (W.bonus-released+(earnings rx W - charge)/2.70))

def split := max (guaranteed W hc).split
  (1+d₀ - (baseline W H).full - floorPrice L hc - windowBalance L hc - S.net)

def later := max (guaranteed W hc).later
  (1+d₀ - (baseline W H).full - floorPrice L hc - R.net)

namespace Receipt
variable {rx W H d₀} (B : Receipt rx W H d₀)

def offers : Additional :=
  let left := 1 + d₀ - (baseline W H).full - floorPrice L hc
  ⟨left - windowBalance L hc - S.net,left - R.net,
    W.bonus - B.released + (earnings rx W - B.charge)/2.70 - floorPrice L hc⟩

def Required (cost : Fin L.m → ℝ) (surviving child : ℝ) : Prop :=
  (∑ i, rest rx W cost i) + surviving - child + B.charge +
    2.70*(B.released + floorPrice L hc - W.bonus) ≤
    13.51 * split W hc H d₀ S + 1.04 * later W hc H d₀ R

theorem modified (hn : 3 ≤ n+1) (unit : lpCost c x = 1) :
    Modified W hc H d₀ (B.offers hc S R) := by
  dsimp only [Modified,improvement,offers]
  refine ⟨fun _ => (S.tour hn hc hx unit).mono ?_, fun _ => (R.tour hn hc hx unit).mono ?_,
    fun _ => B.tour.mono ?_⟩ <;> exact le_of_eq (by ring)

theorem deliver (hn : 3 ≤ n+1) (unit : lpCost c x = 1)
    {cost : Fin L.m → ℝ} {surviving child : ℝ} (fund : B.Required hc S R cost surviving child) :
    ∃ (A : Additional) (other : Fin L.m → ℝ),
      Modified W hc H d₀ A ∧
      (∀ i, L.price i * cost i ≤ spendable W i + other i) ∧
      (∑ i, other i) + surviving - child ≤ 13.51*A.split + 1.04*A.later + 2.70*A.spokes := by
  let A := (guaranteed W hc).best (B.offers hc S R)
  refine ⟨A,fun i => L.price i * cost i - spendable W i,
    Modified.best W (no_improvement W hc _ _) (B.modified hc S R hn unit),?_,?_⟩
  · intro i
    exact le_of_eq (by ring)
  have b : (B.offers hc S R).spokes ≤ A.spokes := le_max_right _ _
  have a : earnings rx W = 2.70 * (B.offers hc S R).spokes + B.charge +
      2.70*(B.released + floorPrice L hc - W.bonus) := by
    dsimp only [offers]
    ring
  change (∑ i, rest rx W cost i) + surviving - child + B.charge +
    2.70*(B.released + floorPrice L hc - W.bonus) ≤
      13.51 * A.split + 1.04 * A.later at fund
  rw [rest_sum rx W cost]
  change (∑ i, rest rx W cost i) + earnings rx W + surviving - child ≤ _
  linarith only [fund,a,b]
end Receipt

def originalReceipt (P : ForestPlan rx W) (hn : 3 ≤ n+1) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) :
    let g := metricData hn hc hx unit ht
    Receipt rx W (g.H D.u) (g.D D.u) where
  charge := P.charge
  released := P.released
  tour := by
    apply (P.build.honest_income hn hc unit ht hT).mono
    have low : earnings rx W - P.charge ≤ P.build.income := sub_le_iff_le_add.mpr (P.paid full)
    exact sub_le_sub_left (add_le_add le_rfl (div_le_div_of_nonneg_right low (by norm_num))) _

theorem original_required (P : ForestPlan rx W) (hn : 3 ≤ n+1) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (cost : Fin L.m → ℝ) (surviving child : ℝ) :
    let g := metricData hn hc hx unit ht
    (originalReceipt rx W hc P hn unit ht hT full).Required hc S R cost surviving child ↔
      P.Required hc (g.H D.u) (g.D D.u) S R cost surviving child := Iff.rfl

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Receipt.deliver
#print axioms Reservations.Assembly.Discount.Cutoff.original_required
