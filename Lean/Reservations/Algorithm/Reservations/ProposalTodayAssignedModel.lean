import Reservations.ProposalTodayAssignedPoints
import Reservations.ProposalTodayRatio

/-!
# The lower endpoint and multiplier in the assigned calculation (§8)

The threshold a is the point where the assignment multiplier first
exceeds one. The flag indicates whether the mass at that point is
below 0.25. All other auxiliary parameters are lower bounds used only
inside this numerical proof.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
set_option maxHeartbeats 4500000
set_option maxRecDepth 12500

def cut (l : ℝ) := (0.845-l)/2
def den (l : ℝ) := 0.845-3.5*l
def mult (l u : ℝ) := max 1 ((2*u-2.5*l)/den l)
def peak (l e : ℝ) := cut l-e/2
def mid (l e f : ℝ) := 0.25 + f*(peak l e - 0.25)
def rate (f : ℝ) := 1/3-f/12
def first (e r u : ℝ) := 1-u-e+r*e/2
def lower (e r m u : ℝ) := 1-2*u+m+(r/2-1/2)*e
def upper (e r u ξ : ℝ) := u+(r-ξ)*e
def priceI (e u T ξ : ℝ) :=
  let m := u-T-e/2
  factor e u T m (1-u-e/2)
    (max (prob e 0 * firstW e 0 u 0 T (weight m))
         (prob e 0 * secondW e u (1/2-ξ) (weight m)))
def priceY (e u T : ℝ) :=
  factor e u 0 u (max (u+e/2) (1-u-e-T)) (prob e 0 * firstW e 0 u 0 0 (weight u))
def scale (q e : ℝ) := q*retention*(1-e/2)

structure Model (l e q c η f A B : ℝ) extends Points l e q c η f A B where
  lo : 0 ≤ l
  hi : e ≤ 0.24
  start : l ≤ e
  step : e ≤ l+0.01
  positive : 0 < q
  small : c = 0.97 ∨ (c = 1 ∧ 0.12 ≤ l)
  wide : η = 0.98 ∨ (η = 1 ∧ 0.06 ≤ l)
  cap : (f = 0 ∧ 0.25 ≤ peak l e) ∨ (f = 1 ∧ peak l e ≤ 0.25)
  short : A*(0.15-e/2) ≤ cut l-e
  middle : B*(mid l e f-e/2) ≤ cut l-e

variable {l e q c η f A B m u : ℝ} (D : Model l e q c η f A B)
include D

theorem Model.nn : 0 ≤ e := D.lo.trans D.start
theorem Model.pt : 0 < den l := by unfold den; linarith only [D.start,D.hi]
theorem Model.top : e < cut l ∧ cut l ≤ 0.5 := by
  unfold cut
  constructor <;> linarith only [D.lo,D.start,D.hi]
theorem Model.base : 0.15 ≤ peak l e := by
  unfold peak cut
  linarith only [D.start,D.hi]
theorem Model.mid_range : 0.15 ≤ mid l e f ∧ mid l e f ≤ 0.25 ∧ mid l e f ≤ peak l e := by
  have h := D.base
  rcases D.cap with ⟨rfl,h1⟩|⟨rfl,h1⟩ <;> unfold mid <;> constructor
  all_goals first | constructor <;> linarith | linarith

theorem Model.rate_ge : 1/4 ≤ rate f := by
  rcases D.cap with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [rate]

theorem Model.limit (h : peak l e ≤ m) : rate f ≤ weight m := by
  have ha := D.base.trans h
  rw [weight,ite_eq_right ha.not_gt]
  rcases D.cap with ⟨rfl,h1⟩|⟨rfl,h1⟩
  · rw [ite_eq_right (h1.trans h).not_gt]; norm_num [rate]
  split <;> norm_num [rate]

theorem Model.cost : 0 < c ∧ c ≤ 1 := by
  rcases D.small with rfl | ⟨rfl,_⟩ <;> norm_num
theorem Model.discount : 0 < η ∧ η ≤ 1 := by
  rcases D.wide with rfl | ⟨rfl,_⟩ <;> norm_num

theorem Model.scale_pos : 0 < scale q e :=
  mul_pos (mul_pos D.positive (by norm_num [retention])) (by linarith only [D.hi])

theorem Model.mult_before (h : u ≤ cut l) : mult l u = 1 := by
  unfold cut at h
  exact max_eq_left ((div_le_iff₀ D.pt).mpr (by unfold den;linarith))

theorem Model.mult_after (h : cut l ≤ u) : mult l u = (2*u-2.5*l)/den l := by
  unfold cut at h
  exact max_eq_right ((le_div_iff₀ D.pt).mpr (by unfold den;linarith))

theorem Model.mult_pos (u : ℝ) : 0 < mult l u := zero_lt_one.trans_le (le_max_left _ _)

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.Model.mult_after
