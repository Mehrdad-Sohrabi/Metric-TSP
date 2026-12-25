import Reservations.HeadDropCases
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The second-drop estimate at regional prices
The candidate contribution, the remaining amount at the poles and
the saved joint amount use the same schedule and the same actual
incoming matrix. No additional split test is assumed.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod
open scoped Classical
set_option maxHeartbeats 4200000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (root : Fin (n+1)) (P : d.Region)

local notation "𝕄" => lossCell hn C L hc hK (T := T) root P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "W" => firstWeights C L hc hK (T := T) root

def poleDue :=
  headCoeff * (F * (candidateD L P + (𝕄).poleAmount (edgeGraph (C.tree P)) (poleFee P))) -
    savings L P

theorem second_poles :
    headCoeff * secondCost hn C L hc hK (T := T) W root P -
      (∑ U ∈ (L.localPlan P).final, localExtra P U) ≤
    poleDue hn C L hc hK (T := T) root P := by
  have hp := (𝕄).all_counts (child_connected C P) (poleFee P) (fun u _ => poleFee_nn P hx u)
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (F_nn (parent_excess_nn P hx))) head_nn
  have h' := extraDebit_paid hn C L hc hK (T := T) root P
  rw [loss_eq]
  unfold poleDue
  linarith only [h,h']

theorem all_poles :
    headCoeff * (∑ R : d.Region, R.price*secondCost hn C L hc hK (T := T) W root R) -
    L.sumFinal localExtra ≤
    ∑ R : d.Region, R.price * poleDue hn C L hc hK (T := T) root R := by
  unfold Bands.Schedules.sumFinal
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm,← mul_sub]
  exact mul_le_mul_of_nonneg_left (second_poles hn C L hc hK root R) (d.positive R.level).le

end Reservations.Laminar.HeadT1

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 4700000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n
local notation "W" => HeadT1.firstWeights C 𝕃 hc ht (T := K₀) 𝕣

def poleBalance (β : ℝ) :=
  (∑ P : (𝔇).Region, P.price * HeadT1.poleDue 𝕟 C 𝕃 hc ht (T := K₀) 𝕣 P) -
    (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals, ownRoom (x := x) (s := s) (hs := hs) hc U) -
    (poleCost:ℝ)*(3/2-β+precision)

theorem second_le_poles (β : ℝ) :
    secondBalance hc hx C ht W β ≤ poleBalance hc hx C ht β := by
  have h := HeadT1.all_poles 𝕟 C 𝕃 hc ht (T := K₀) 𝕣
  have h' : (𝕃).sumFinal HeadT1.localExtra = (𝕃).sumFinal extraHead := rfl
  rw [h'] at h
  unfold secondBalance poleBalance
  linarith only [h]

theorem reached_le_poles (β : ℝ) :
    reachedBalance hc hx C ht W β ≤ poleBalance hc hx C ht β :=
  (reached_le_second hc hx C ht W (HeadT1.first_prefers C 𝕃 hc ht 𝕣) β).trans
    (second_le_poles hc hx C ht β)

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.reached_le_poles
