import Reservations.SpokeAdvanceSideSolo
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Incidence and fixed credits for a wide reverse partner

Retain σb from the primary incidence estimate and the incoming half
of the actual assigned pool. Together with the chosen fixed credit
these pay even the endpoint of the wide interval.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

theorem primary_reverse_spare (full : (L.localPlan (L.site i)).Full)
    (h : soleReverse L i) (hp : L.Principal i) :
    reverseDemand L i + needyCap L i + (Sites.σ:ℝ)*(L.trial i).b ≤
      siteY L L.sideCredit i + savingPair L i := by
  have hs := shortLoss_nn L i
  have hh := savingPair_nonneg L i
  have hm := (L.localPlan _).mateDifference_nn (L.in_plan i)
  have hd := missingAt_le L i (smallerEnd L i)
  rw [farLoss_eq] at hd
  have hσ := Grid.sc_le (by decide +kernel : Sites.σ ≤ 23/1000)
  push_cast at hσ
  have hσ' : (Sites.σ:ℝ)*(L.trial i).b ≤ 0.023*shortLoss L i := by
    rw [shortLoss]
    linarith only [mul_le_mul_of_nonneg_right hσ (L.valid i).2.1,
      ((L.localPlan _).high_bounds hx (L.in_plan i)).1]
  by_cases hz : (L.localPlan (L.site i)).D ≤ 0
  · have hk := keep_if_closed (reverse_open h) (fun he => hz.not_gt he.2)
    linarith only [hσ',hs,hh,reverse_bound L i hk,zero_simple L i hp hz]
  have hn : openPrimary L i := ⟨hp,lt_of_not_ge hz⟩
  have hb := primary_simple L i hn
  by_cases hk : keepMate L i
  case neg =>
    rw [reverseDemand,ite_eq_right hk]
    have hc : needyCap L i ≤ savingPair L i + 0.8*mateDifference x (L.step i) := by
      by_cases hδ : mateDifference x (L.step i) ≤ (L.trial i).z
      · have hi : needyCap L i ≤ singleCap L i := min_le_min (by norm_num) le_rfl
        linarith only [hi,single_cap_paid L i hδ,hm]
      linarith only [hδ,hh,(L.valid i).2.2.2,show (0.16:ℝ) ≤ f by norm_num [f],
        show needyCap L i ≤ 0.084 from min_le_left ..]
    linarith only [hσ',hs,hm,hd,hb,hc,
      mul_le_mul_of_nonneg_right needy_rates.2.1 (missingAt_nn L i (smallerEnd L i))]
  have hr := reverse_bound L i hk
  by_cases ha : missingAt L i (smallerEnd L i) ≤ (Column.theta:ℝ)
  · have he : eligibleEnd L i (smallerEnd L i) := ⟨reverse_open h,hn,
      ⟨(smallerEnd_spec L i).1,h.2.2.1,(smallerEnd_spec L i).2.trans_le (high_small_bound L i)⟩,ha⟩
    have hv : ¬offersFinal L i (smallerEnd L i) := by
      intro ho
      have ht := reverse_kept h hk
      rw [freeOutput,ite_eq_left ⟨he,ho⟩] at ht
      linarith only [ht,ha,show (fH:ℝ)+(Column.theta:ℝ) < 1 by norm_num [fH,Column.theta]]
    linarith only [hr,hh,hs,hσ',later_simple L i full he hv]
  linarith only [ha,hr,hh,hs,hσ',hm,hb,hd,needy_rates.2.2.1]

theorem reverse_volume (full : (L.localPlan (L.site i)).Full) (hq : LowDirections L rx q)
    (h : soleReverse L i) :
    1 - (L.trial i).z - (Sites.q:ℝ)*(L.trial i).z ≤ q i (largerEnd L i) := by
  have h₁ := (low_fixed_at L rx full h.1 (((hq i).2 h.1).1 _ (largerEnd_spec L i).1)).1
  have hl : (L.localPlan (L.site i)).hasLow (L.step i) (largerEnd L i) = true := h.2.2.2
  rw [lowFixed,ite_eq_left hl,Sites.chosen,Rat.cast_mul,Rat.cast_sub,Rat.cast_sub,
    Rat.cast_one,Rat.cast_mul,exactRate_cast] at h₁
  have hs : (0:ℝ) < Sites.σ := by exact_mod_cast (by decide +kernel : (0:ℚ) < Sites.σ)
  exact le_of_mul_le_mul_left h₁ hs

theorem reverse_payment (full : (L.localPlan (L.site i)).Full) (hq : LowDirections L rx q)
    (h : soleReverse L i) (hp : L.Principal i) :
    reverseDue L rx i ≤
      (Sites.chosen (exactRate L rx i):ℝ) + (gamma:ℝ)/2*q i (largerEnd L i) := by
  have he := (L.localPlan _).primary_no_surcharge hx full (L.in_plan i) h.1 hp
  have hz := (low_domain L rx i h.1).1
  have hw := Grid.sc_le (Sites.wide_funds hz)
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
    Rat.cast_sub,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,
    Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,exactRate_cast,
    show ((0.204:ℚ):ℝ) = 0.204 by norm_num,show ((35.5:ℚ):ℝ) = 35.5 by norm_num,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl,
    show Sites.θ = Column.theta from rfl,show Sites.f = f from rfl] at hw
  have hq' := mul_le_mul_of_nonneg_left (reverse_volume full hq h)
    (div_nonneg gamma_nn (by norm_num : (0:ℝ) ≤ 2))
  rw [reverseDue,he,unusedFixed]
  linarith only [hw,hq',low_margin_bound L rx i,primary_reverse_spare full h hp,
    wide_surcharge_bound rx h]

end Reservations.Assembly
