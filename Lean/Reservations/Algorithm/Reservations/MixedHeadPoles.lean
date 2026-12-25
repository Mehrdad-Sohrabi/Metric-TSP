import Reservations.MixedHeadChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Discharging the low remaining candidate term in the second drop
Cleared directions give zero loss at every parent containing the root.
For a surviving root-free parent through y, the tested full comparison
pays all candidate contributions. Its excess over F(e) is left as credit.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod
open scoped Classical
set_option maxHeartbeats 4300000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => lossCell hn C L hc hK (T := T) 𝕣 P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "W" => firstWeights C L hc hK (T := T) 𝕣

theorem root_visits_zero (hr : 𝕣 ∈ P.P) (f : Fin (Fintype.card C.Edge) → Bool → ℕ → ℝ) :
    visits hn C W 𝕣 P f = 0 := by
  unfold visits
  refine sum_eq_zero fun j _ => ?_
  split
  · rfl
  rename_i hcl
  refine sum_eq_zero fun b _ => sum_eq_zero fun i _ => ?_
  split
  · rename_i hi
    have hf := reached_free hn C W 𝕣 j b hcl i
    rw [hi] at hf
    exact (hf hr).elim
  rfl

theorem root_second_zero (hr : 𝕣 ∈ P.P) :
    secondCost hn C L hc hK (T := T) W 𝕣 P = 0 := by
  unfold secondCost incoming kept
  simp only [root_visits_zero hn C L hc hK P hr,sum_const_zero,sub_self]

def mixedDue :=
  if 𝕣 ∈ P.P then -(∑ U ∈ (L.localPlan P).final, localExtra P U)
  else poleDue hn C L hc hK (T := T) 𝕣 P + priceChange L (bestSplit L) P

theorem second_mixed :
    headCoeff * secondCost hn C L hc hK (T := T) W 𝕣 P -
      (∑ U ∈ (L.localPlan P).final, localExtra P U) + priceChange L (bestSplit L) P ≤
    mixedDue hn C L hc hK (T := T) P := by
  unfold mixedDue
  split
  · rename_i hr
    rw [root_second_zero hn C L hc hK P hr,mul_zero,zero_sub]
    exact add_le_of_nonpos_right (best_nonpos L P)
  exact add_le_add (second_poles hn C L hc hK 𝕣 P) le_rfl

theorem mixed_low (h : lowParent L P) :
    mixedDue hn C L hc hK (T := T) P ≤
      headCoeff * (F * (𝕄).poleAmount (edgeGraph (C.tree P)) (poleFee P)) -
        savings L P - headCoeff * ((1-F) * candidateD L P) := by
  rw [mixedDue,ite_eq_right h.1,poleDue]
  linarith only [best_low L P h]

theorem mixed_low_le (h : lowParent L P) :
    mixedDue hn C L hc hK (T := T) P ≤
      headCoeff * (F * (𝕄).poleAmount (edgeGraph (C.tree P)) (poleFee P)) -
        savings L P :=
  (mixed_low hn C L hc hK P h).trans (sub_le_self _ (mul_nonneg head_nn
    (mul_nonneg (sub_nonneg.mpr (F_le _)) (candidateD_nn L P))))

theorem all_mixed :
    headCoeff * (∑ R : d.Region, R.price*secondCost hn C L hc hK (T := T) W 𝕣 R) -
    L.sumFinal localExtra + (∑ R : d.Region, R.price*priceChange L (bestSplit L) R) ≤
    ∑ R : d.Region, R.price * mixedDue hn C L hc hK (T := T) R := by
  unfold Bands.Schedules.sumFinal
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm,← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left (second_mixed hn C L hc hK R) (d.positive R.level).le

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.all_mixed
#print axioms Reservations.Laminar.HeadT1.mixed_low_le
