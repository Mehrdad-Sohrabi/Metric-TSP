import Reservations.PairMissing

/-!
# Section 4 incidence for the actual removal schedule
The exterior, missing, above-interval, allocation and component hypotheses
of the pricing ledger follow from the LP point and the child graph.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1300000

variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Region.Schedule
variable {R : Region d} (q : Schedule R R.children)

def ledger (hx : x ∈ subtourLP n) (r : Fin n) (credit : Step n → ℝ) :
    Incidence.Region (Step n) where
  indices := q.steps
  step := q.account hx credit
  D := q.D
  g := cellCharge x r R.P
  high := R.twice/2
  outside := q.outside
  finalHigh := q.finalHigh
  nnD := le_max_right _ _
  nng := cellCharge_nonneg hx r R.upper.nonempty
  nnHigh := div_nonneg (sum_nonneg fun _ h => R.up_nn hx h) (by norm_num)
  nnOut := sum_nonneg fun _ _ => add_nonneg (R.outer_nn hx _) (R.outer_nn hx _)
  nnFinal := sum_nonneg fun _ h => (q.bounds_unpriced hx h).1
  nnSites := by
    intro s hs
    rw [account,dite_eq_left hs]
    exact (q.high_bounds hx hs).1
  components := by
    refine le_trans (le_of_eq ?_) (q.components hx)
    exact sum_congr rfl fun s hs => by rw [account,dite_eq_left hs]
  missing_bound := by
    intro h
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine (q.missing_bound hx r h).trans_eq (congrArg (cellCharge x r R.P - q.outside + R.twice + ·) ?_)
    exact sum_congr rfl fun s hs => by rw [account,dite_eq_left hs]; rfl
  allocations := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine le_trans (le_of_eq ?_) ((q.allocation_bound hx).trans_eq (congrArg (q.outside + R.twice + ·) ?_))
    · exact congrArg ((2:ℝ) * ·) (sum_congr rfl fun s hs => by rw [account,dite_eq_left hs]; rfl)
    · exact sum_congr rfl fun s hs => by rw [account,dite_eq_left hs]
  outside_bound := by
    intro _
    refine (q.outside_bound hx).trans_eq ?_
    exact sum_congr rfl fun s hs => by rw [account,dite_eq_left hs]
  ends := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine le_trans (le_of_eq (congrArg (q.finalHigh + ·) ?_)) (q.high_total hx)
    exact sum_congr rfl fun s hs => by rw [account,dite_eq_left hs]

theorem ledger_H (hx : x ∈ subtourLP n) (r : Fin n) (credit : Step n → ℝ) :
    (q.ledger hx r credit).totalH = ∑ s ∈ q.steps, (s.trial x).H := by
  change (∑ s ∈ q.steps, (q.account hx credit s).H) = _
  exact sum_congr rfl fun s hs => by rw [account,dite_eq_left hs]

theorem ledger_count (hx : x ∈ subtourLP n) (r : Fin n) (credit : Step n → ℝ) :
    (q.ledger hx r credit).count = (q.pieces.card:ℝ) - 1 +
      ∑ s ∈ q.steps, if s.increase R = 0 then 0 else credit s := by
  rw [q.piece_count,add_sub_cancel_left,← sum_add_distrib]
  change (∑ s ∈ q.steps, (((q.account hx credit s).q:ℝ)+(q.account hx credit s).credit)) = _
  exact sum_congr rfl fun s hs => by rw [account,dite_eq_left hs]

end Region.Schedule

namespace Schedules
variable {hx : x ∈ subtourLP n} (P : Schedules d hx)

/-- Weighted above-interval incidence, counting both child ends. -/
def aboveMass := ∑ R : Region d, R.price * R.twice
def missing := ∑ R : Region d, R.price * (P.localPlan R).D
def exterior := ∑ R : Region d, R.price * (P.localPlan R).outside
def unpriced := ∑ R : Region d, R.price * (P.localPlan R).finalHigh
def counts (r : Fin n) (credit : Region d → Region.Step n → ℝ) :=
  ∑ R : Region d, R.price * ((P.localPlan R).ledger hx r (credit R)).count
def payments (r : Fin n) (credit : Region d → Region.Step n → ℝ) :=
  ∑ R : Region d, R.price * ((P.localPlan R).ledger hx r (credit R)).pay Incidence.paperRates

theorem incidence (r : Fin n) (credit : Region d → Region.Step n → ℝ) :
    let k := Incidence.paperRates
    k.d * P.missing + k.mg * P.exterior - k.R * P.counts r credit +
      P.payments r credit + k.cQ * P.unpriced ≤
    k.d * (∑ R : Region d, R.price * cellCharge x r R.P) + k.d * aboveMass (d := d) +
      k.d * (∑ i, P.price i * (P.trial i).H) +
      (k.b₀ + max k.cQ k.b₁) * aboveMass (d := d) := by
  let L := fun R : Region d => (P.localPlan R).ledger hx r (credit R)
  have h := Incidence.incidence univ L Region.price Incidence.paperRates
    (fun R _ => (d.positive R.level).le)
    (fun R _ _ hs => (P.localPlan R).theta hx (credit R) hs)
  have hM : 2 * (∑ R, R.price * (L R).high) = aboveMass (d := d) := by
    rw [mul_sum]
    refine sum_congr rfl fun R _ => ?_
    change 2 * (R.price * (R.twice / 2)) = _
    ring
  have hH : (∑ R, R.price * (L R).totalH) = ∑ i, P.price i * (P.trial i).H := by
    have hh := P.by_region (fun R s => R.price * (s.trial x).H)
    refine Eq.trans ?_ hh.symm
    refine sum_congr rfl fun R _ => ?_
    unfold L
    rw [Region.Schedule.ledger_H,mul_sum]
  rw [hM,hH] at h
  exact h

end Schedules
end Reservations.Bands
