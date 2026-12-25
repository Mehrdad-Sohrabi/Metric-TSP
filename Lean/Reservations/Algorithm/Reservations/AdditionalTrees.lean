import Reservations.ConnectorGains
import Reservations.SwitchFunds
import Reservations.MarginFunds

/-!
# Three additional pair-tree comparisons

Given completed plans and their edge prices, the odd tests, simultaneous
restoration and Hamiltonian tours need no separate hypotheses. For the
two connector families it is enough to bound the prices of the possible
completions, independent of the parity choices.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Column Bands Bands.Schedules
open Incidence Incidence.Plan Incidence.Plan.Attachments Attachments.Connectors
set_option maxHeartbeats 2600000
variable {n : ℕ} {c x d' : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)} (Q : Realized L T)

/-- The connector plan carries the data for every deactivation outcome. -/
structure ConnectorPlan (x d' : Vec n) (m k : ℕ) where
  orders : Family n m k
  past : orders.Causal
  t : Terms k
  valid : ∀ a i, (orders.orders a).Limits x d' t i

/-- The switch plan allows redirection to either available branch label. -/
structure SpokePlan (x d' : Vec n) (m k : ℕ) where
  template : Plan n m
  extra : Attachments template k
  replace : Switches extra
  unit : Fin k → ℝ
  h : Fin k → ℝ
  s : Fin k → ℝ
  valid : ∀ i, replace.Scheduled i x d' (unit i) (h i) (s i)

variable {m k m' k' m'' k'' : ℕ}

def ConnectorPlan.gain (B : ConnectorPlan x d' m k) := ∑ i, B.t.gain i
def ConnectorPlan.bounded (B : ConnectorPlan x d' m k) (b : ℝ) :=
  ∀ a, (B.orders.orders a).benchmark x d' B.t ≤ b

theorem ConnectorPlan.tour (B : ConnectorPlan x d' m k)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d' e) {b : ℝ} (h : B.bounded b) :
    TourAt c (b + 1/2 - B.gain) := by
  obtain ⟨a,ha⟩ := B.orders.gain_tour B.past hn hc hx d' hd B.t B.valid
  rw [unit] at ha
  exact ha.mono (sub_le_sub (add_le_add (h a) le_rfl) le_rfl)

def SpokePlan.net (S : SpokePlan x d' m k) :=
  let M := S.template
  cost d' M.full - (∑ i, both (M.rate x i) (d' (M.alt i)) (d' (M.a i)) (d' (M.b i))) -
    ∑ i, S.unit i*(S.h i/2*S.replace.excessRise i x +
      (2-0.734)*(S.h i-S.s i)/0.734)

theorem SpokePlan.tour (S : SpokePlan x d' m k)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d' e) :
    TourAt c (S.net + 1/2) := by
  have h := S.replace.scheduled_tour hn hc hx d' hd S.unit S.h S.s S.valid
  rw [unit] at h
  apply h.mono
  dsimp only [net]
  exact le_of_eq (by ring)

variable (B : ConnectorPlan x d' m k) (C : ConnectorPlan x d' m' k') (S : SpokePlan x d' m'' k'')

def proposals (hc : IsMetric c) (H D₀ : ℝ) : Additional :=
  ⟨B.gain,C.gain,1+D₀-(baseline Q H).full-floorPrice L hc-S.net⟩

theorem three_trees (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d' e) {H D₀ : ℝ}
    (split : B.bounded (1+D₀-(baseline Q H).full-floorPrice L hc-windowBalance L hc))
    (later : C.bounded (1+D₀-(baseline Q H).full-floorPrice L hc)) :
    Modified Q hc H D₀ (proposals Q B C S hc H D₀) := by
  dsimp only [Modified,proposals,improvement]
  refine ⟨fun _ => (B.tour hn hc hx unit hd split).mono ?_,
    fun _ => (C.tour hn hc hx unit hd later).mono ?_,
    fun _ => (S.tour hn hc hx unit hd).mono ?_⟩ <;> exact le_of_eq (by ring)

end Reservations.Grid
