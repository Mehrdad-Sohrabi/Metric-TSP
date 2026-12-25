import Reservations.SiteFarthestFunds
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Actual farthest-contact choice at positive-deficit primaries (§12)

The primary coefficients of b, D′ and m are all at least d after
the path correction. This permits the same outgoing rule at either
small endpoint when D′ exceeds z.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx)

def needsFar (i : Fin L.m) :=
  highSingle L i ∧ highSecond L i = false ∧ (L.step i).increase (L.site i) = 0 ∧
    0 < (L.localPlan (L.site i)).D ∧ highCount L i = 0

def FarOffer (i : Fin L.m) (u : ℝ) : Prop :=
  ∃ v ∈ (L.step i).C, v ∈ (L.localPlan (L.site i)).final ∧
    (L.site i).graph.Adj (smallerEnd L i) v ∧
    u ≤ 1 ∧ u ≤ (L.site i).link (smallerEnd L i) v

/-- The principal member has no mate difference in its own outside mass. -/
def farThreshold (i : Fin L.m) :=
  if smallerEnd L i = (L.step i).U then shortLoss L i else farLoss (L.site i) (L.step i)

theorem farThreshold_nn (i : Fin L.m) : 0 ≤ farThreshold L i := by
  unfold farThreshold
  split
  · exact shortLoss_nn L i
  exact farLoss_nn L i

theorem threshold_contact (i : Fin L.m) (hi : highSingle L i)
    (hq : (L.localPlan (L.site i)).Full) (ht : farThreshold L i ≤ (theta:ℝ)) :
    ∃ v ∈ (L.step i).C, (L.site i).graph.Adj (smallerEnd L i) v ∧
      1 - (L.trial i).z - farThreshold L i ≤ (L.site i).link (smallerEnd L i) v := by
  unfold farThreshold at ht ⊢
  split at ht
  · rename_i he
    rw [ite_eq_left he]
    exact one_small_first L i hi hq he ht
  rename_i he
  rw [ite_eq_right he]
  exact one_small_farthest L i hi hq ht

def FarDirections (a : Fin L.m → ℝ) : Prop :=
  ∀ i, 0 ≤ a i ∧ (0 < a i → needsFar L i ∧ FarOffer L i (a i)) ∧
    (needsFar L i → farThreshold L i ≤ (Column.theta:ℝ) →
      1 - (L.trial i).z - farThreshold L i ≤ laterFund L i + a i)

theorem far_directions (full : ∀ R, (L.localPlan R).Full) :
    ∃ a, FarDirections L a := by
  have single (i : Fin L.m) : ∃ u : ℝ, 0 ≤ u ∧ (0 < u → needsFar L i ∧ FarOffer L i u) ∧
      (needsFar L i → farThreshold L i ≤ (Column.theta:ℝ) →
        1 - (L.trial i).z - farThreshold L i ≤ laterFund L i + u) := by
    by_cases h : needsFar L i ∧ farThreshold L i ≤ (Column.theta:ℝ)
    · obtain ⟨v,hv,ha,he⟩ := threshold_contact L i h.1.1 (full _) h.2
      by_cases hf : v ∈ (L.localPlan (L.site i)).final
      · have hz : (0:ℝ) ≤ (L.trial i).z :=
          (show (0:ℝ) ≤ fH by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ fH)).trans h.1.1.1
        refine ⟨min 1 ((L.site i).link (smallerEnd L i) v),
          le_min zero_le_one ((L.site i).link_nn hx _ _),
          fun _ => ⟨h.1,v,hv,hf,ha,min_le_left ..,min_le_right ..⟩,fun _ _ => ?_⟩
        exact le_add_of_nonneg_of_le (laterFund_nn L i h.1.2.2.1)
          (le_min (by linarith only [farThreshold_nn L i,hz]) he)
      refine ⟨0,le_rfl,fun h => (lt_irrefl _ h).elim,fun _ _ => ?_⟩
      rw [add_zero]
      exact he.trans ((L.localPlan (L.site i)).later_mate_gap hx (L.in_plan i) h.1.2.2.1
        (smallerEnd_spec L i).1 hv hf)
    exact ⟨0,le_rfl,fun h => (lt_irrefl _ h).elim,fun hn ht => (h ⟨hn,ht⟩).elim⟩
  choose a ha using single
  exact ⟨a,ha⟩

theorem far_rate_comparison :
    (gamma:ℝ) ≤ ((d:ℝ)-gamma)*Column.theta ∧ 2*(gamma:ℝ) ≤ d ∧
    0.640 ≤ ((d:ℝ)-2*gamma)*fH + gamma ∧ 0.640 ≤ (d:ℝ)*Column.theta := by
  have h₁ : (gamma:ℝ) ≤ ((d:ℝ)-gamma)*Column.theta := by
    exact_mod_cast (by decide +kernel : gamma ≤ (d-gamma)*Column.theta)
  have h₂ : 2*(gamma:ℝ) ≤ d := by exact_mod_cast (by decide +kernel : 2*gamma ≤ d)
  have h₃ := Grid.sc_le (by decide +kernel : 640/1000 ≤ (d-2*gamma)*fH+gamma)
  have h₄ := Grid.sc_le (by decide +kernel : 640/1000 ≤ d*Column.theta)
  push_cast at h₃ h₄
  exact ⟨h₁,h₂,by linarith only [h₃],by linarith only [h₄]⟩

theorem far_payment {a : Fin L.m → ℝ} (ha : FarDirections L a) {i : Fin L.m}
    (h : needsFar L i) :
    (gamma:ℝ)*(1-(L.trial i).z)+(gamma:ℝ)*shortLoss L i ≤
      (d:ℝ)*farLoss (L.site i) (L.step i) + (gamma:ℝ)*laterFund L i + (gamma:ℝ)*a i ∧
    ((L.trial i).z ≤ mateDifference x (L.step i) →
      0.640 ≤ (d:ℝ)*farLoss (L.site i) (L.step i) + (gamma:ℝ)*laterFund L i +
        (gamma:ℝ)*a i) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := far_rate_comparison
  have hf := farLoss_eq L i
  have hl := mul_nonneg gamma_nn (laterFund_nn L i h.2.2.1)
  have hm := mul_nonneg gamma_nn (ha i).1
  have hh := mul_le_mul_of_nonneg_left (show shortLoss L i ≤ farLoss (L.site i) (L.step i) by
    linarith only [hf,(L.localPlan (L.site i)).mateDifference_nn (L.in_plan i)]) gamma_nn
  by_cases ht : farLoss (L.site i) (L.step i) ≤ (Column.theta:ℝ)
  · have le : farThreshold L i ≤ farLoss (L.site i) (L.step i) := by
      unfold farThreshold
      split
      · rw [hf]
        exact le_add_of_nonneg_right ((L.localPlan _).mateDifference_nn (L.in_plan i))
      exact le_rfl
    have hxw := mul_le_mul_of_nonneg_left
      ((sub_le_sub_left le (1-(L.trial i).z)).trans ((ha i).2.2 h (le.trans ht))) gamma_nn
    have hk := mul_le_mul_of_nonneg_right h₂ (farLoss_nn L i)
    refine ⟨by linarith only [hh,hxw,hk],fun hd => ?_⟩
    have hg := mul_le_mul_of_nonneg_left (show (L.trial i).z ≤ farLoss (L.site i) (L.step i)
      by linarith only [hf,hd,shortLoss_nn L i]) (show 0 ≤ (d:ℝ)-gamma by
        linarith only [h₂,gamma_nn])
    have hp := mul_le_mul_of_nonneg_left h.1.1 (sub_nonneg.mpr h₂)
    linarith only [hg,hp,hxw,h₃]
  have hgd : 0 ≤ (d:ℝ)-gamma := by linarith only [h₂,gamma_nn]
  have hk := mul_le_mul_of_nonneg_left (le_of_not_ge ht) hgd
  have hb := mul_le_mul_of_nonneg_left (le_of_not_ge ht)
    (show (0:ℝ) ≤ d by linarith only [h₂,gamma_nn])
  have hz := mul_nonneg gamma_nn ((show (0:ℝ) ≤ fH by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ fH)).trans h.1.1)
  exact ⟨by linarith only [hh,hz,hk,h₁,hl,hm],fun _ => by linarith only [h₄,hb,hl,hm]⟩

end Reservations.Assembly
