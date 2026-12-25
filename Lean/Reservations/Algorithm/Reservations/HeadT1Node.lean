import Reservations.HeadT1Traffic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Eq. head:chain summed by original cell
The mass at the original price is exactly the sum of three payments.
The skipped part only uses Q_D. The continuation part only uses mass
lost strictly below the current cell.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 3900000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool)
  (A : (ofBands d hn).Node)

local notation "D" => cellOf hn C W j b
local notation "m" => Finset.card (sideOf (adjOf C j) b)
local notation "ℓ" => lost hn C L hc hK (T := T) W root j b
local notation "𝔽" => ofBands d hn

def drops : ℝ :=
  ∑ i ∈ range m, if D i = A then ℓ i else 0

def localMass : ℝ :=
  ∑ a : Fin (Fintype.card C.Edge), if Cleared C root a then 0 else
    ∑ side : Bool, drops hn C L hc hK (T := T) W root a side A

theorem localMass_le :
    localMass hn C L hc hK (T := T) W root A ≤ traffic hn C L hc hK (T := T) W root A := by
  unfold localMass traffic
  refine sum_le_sum fun a _ => ?_
  split
  · exact le_rfl
  refine sum_le_sum fun side _ => sum_le_sum fun i hi => ?_
  split
  · rw [suffix_step _ (mem_range.mp hi)]
    refine le_add_of_nonneg_right (sum_nonneg fun k _ => ?_)
    split
    · exact mul_nonneg (stepLoss_nonneg hn C L hc hK W root a side k)
        (le_min zero_le_one (le_max_left _ _))
    exact le_rfl
  exact le_rfl

def three (U : Finset (Fin n)) (s : ℝ) (l q : ℝ) :=
  (Column.mu:ℝ)*birth hc s U*l + (rho:ℝ)*skipped hc s U*q + (rho:ℝ)*birth hc s U*(q-l)

theorem direction_nodes :
    (∑ i ∈ range m, chainPrice hn C L hc hK (T := T) W root j b i) =
      ∑ A : (𝔽).Node, three hc A.val d.u (drops hn C L hc hK (T := T) W root j b A)
        (enters hn C L hc hK (T := T) W root j b A) := by
  unfold three drops enters
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem (D i) (mem_univ _)]
  · simp only [↓reduceIte,chainPrice,suffix_step _ (mem_range.mp hi)]
    ring
  intro E _ he
  simp [Ne.symm he]

theorem three_sum {ι : Type*} (B : Finset ι) (U : Finset (Fin n)) (s : ℝ) (l q : ι → ℝ) :
    three hc U s (∑ i ∈ B, l i) (∑ i ∈ B, q i) = ∑ i ∈ B, three hc U s (l i) (q i) := by
  simp only [three,← sum_sub_distrib,mul_sum,← sum_add_distrib]

theorem reachedLoss_nodes :
    reachedLoss hn C L hc hK (T := T) W root =
      ∑ A : (𝔽).Node, three hc A.val d.u (localMass hn C L hc hK (T := T) W root A)
        (traffic hn C L hc hK (T := T) W root A) := by
  rw [reachedLoss_chain]
  unfold localMass traffic
  simp_rw [three_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : Cleared C root a
  · simp [ha,three]
  simp only [ite_eq_right ha,three_sum]
  rw [sum_comm]
  exact sum_congr rfl fun side _ => direction_nodes hn C L hc hK W root a side

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.reachedLoss_nodes
