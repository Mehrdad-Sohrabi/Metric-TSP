import Reservations.SiteCaseRequired
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Incidence settlement of the sole-needy assigned-partner row
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1650000
set_option maxRecDepth 4500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {i : Fin L.m}

theorem reverse_bound (L : D.Schedules hx) (i : Fin L.m) (hk : keepMate L i) :
    reverseDemand L i + needyCap L i ≤ 0.45 + 0.49*shortLoss L i := by
  have hg := Grid.sc_le (by decide +kernel : Sites.G₂credit ≤ 36/100)
  push_cast at hg
  rw [reverseDemand,ite_eq_left hk]
  linarith only [hg,mul_le_mul_of_nonneg_right needy_rates.2.1 (shortLoss_nn L i),
    show needyCap L i ≤ 0.084 from min_le_left ..]

theorem reverse_kept (h : soleReverse L i) (hk : keepMate L i) :
    freeOutput L i (smallerEnd L i) = 0 := by
  obtain ⟨U,hu,hh,he⟩ := hk
  have hs : U = smallerEnd L i ∨ U = largerEnd L i := by
    rw [smallerEnd,largerEnd]
    rcases mem_insert.mp hu with h'|h'
    · split <;> simp [h']
    · have hv := mem_singleton.mp h'
      split <;> simp [hv]
  rcases hs with hs|hs
  · exact hs ▸ he
  rw [hs] at hh
  exact (Bool.false_ne_true (hh.symm.trans h.2.2.2)).elim

theorem reverse_primary_value (full : (L.localPlan (L.site i)).Full)
    (h : soleReverse L i) (hp : L.Principal i) :
    reverseDemand L i + needyCap L i ≤ siteY L L.sideCredit i + savingPair L i := by
  have hs₀ := shortLoss_nn L i
  have hh := savingPair_nonneg L i
  have hm := (L.localPlan _).mateDifference_nn (L.in_plan i)
  have hd := missingAt_le L i (smallerEnd L i)
  rw [farLoss_eq] at hd
  by_cases h₀ : (L.localPlan (L.site i)).D ≤ 0
  · have hk := keep_if_closed (reverse_open h) (fun he => h₀.not_gt he.2)
    linarith only [hs₀,hh,reverse_bound L i hk,zero_simple L i hp h₀]
  have hn : openPrimary L i := ⟨hp,lt_of_not_ge h₀⟩
  have hb := primary_simple L i hn
  by_cases hk : keepMate L i
  case neg =>
    rw [reverseDemand,ite_eq_right hk]
    have hca : needyCap L i ≤ savingPair L i + 0.8*mateDifference x (L.step i) := by
      by_cases hδ : mateDifference x (L.step i) ≤ (L.trial i).z
      · have hi : needyCap L i ≤ singleCap L i := min_le_min (by norm_num) le_rfl
        linarith only [hi,single_cap_paid L i hδ,hm]
      linarith only [hδ,hh,(L.valid i).2.2.2,show (0.16:ℝ) ≤ f by norm_num [f],
        show needyCap L i ≤ 0.084 from min_le_left ..]
    linarith only [hs₀,hm,hd,hb,hca,
      mul_le_mul_of_nonneg_right needy_rates.2.1 (missingAt_nn L i (smallerEnd L i)),
      show needyCap L i ≤ 0.084 from min_le_left ..,
      (show 0 ≤ savingPair L i from hh)]
  have hr := reverse_bound L i hk
  by_cases ha : missingAt L i (smallerEnd L i) ≤ (Column.theta:ℝ)
  · have he : eligibleEnd L i (smallerEnd L i) := ⟨reverse_open h,hn,
      ⟨(smallerEnd_spec L i).1,h.2.2.1,(smallerEnd_spec L i).2.trans_le (high_small_bound L i)⟩,ha⟩
    have hv : ¬offersFinal L i (smallerEnd L i) := by
      intro ho
      have ht := reverse_kept h hk
      rw [freeOutput,ite_eq_left ⟨he,ho⟩] at ht
      linarith only [ht,ha,show (fH:ℝ)+(Column.theta:ℝ) < 1 by norm_num [fH,Column.theta]]
    linarith only [hr,hh,hs₀,later_simple L i full he hv]
  linarith only [ha,hr,hh,hs₀,hm,hb,hd,needy_rates.2.2.1]

theorem reverse_primary (rx : RationalData x) (full : (L.localPlan (L.site i)).Full)
    (h : soleReverse L i) (hp : L.Principal i) :
    reverseDue L rx i + componentFees L i ≤ wideSurcharge L rx i := by
  have he := (L.localPlan _).primary_no_surcharge hx full (L.in_plan i) h.1 hp
  have hf : componentFees L i = 0 := by
    have hz : (L.step i).increase (L.site i) = 0 := hp
    simp [componentFees,hz]
  rw [reverseDue,he,hf]
  have hn : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
    linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
  linarith only [hn,reverse_primary_value full h hp,unusedFixed_nonneg L i]

theorem reverse_secondary (rx : RationalData x) (full : (L.localPlan (L.site i)).Full)
    (h : soleReverse L i) (hp : ¬L.Principal i) :
    reverseDue L rx i + componentFees L i ≤ wideSurcharge L rx i +
      (if (L.step i).increase (L.site i) = 1 then 0.17 else 0) := by
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have ht : shortLoss L i ≤ 0.366+high (L.site i) (L.step i) :=
    add_le_add_left ((L.valid i).2.2.1.trans needy_rates.2.2.2.1) _
  have hn : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
    linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
  have hk := keep_if_closed (reverse_open h) (fun he => hp he.1)
  have hr := reverse_bound L i hk
  have he := secondary_simple L i full (reverse_open h) hp
  have hb := unusedFixed_nonneg L i
  have h0 := savingPair_nonneg L i
  rw [reverseDue]
  split
  · linarith only [hh,ht,hn,hr,he,hb,h0]
  next hq =>
    have hq' : 2 ≤ (L.step i).increase (L.site i) := by
      change (L.step i).increase (L.site i) ≠ 0 at hp
      omega
    linarith only [hh,ht,hn,hr,he,hb,h0,secondary_multiple L i hq',
      (L.localPlan (L.site i)).surcharge_bound (L.step i) h.1]
end Reservations.Assembly
