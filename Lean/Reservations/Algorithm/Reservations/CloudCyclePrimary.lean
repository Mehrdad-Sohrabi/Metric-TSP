import Reservations.CloudAcyclicRatesV
import Reservations.SiteFarSettlement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The primary high-rate case with positive deficit
When the mate is large, the small endpoint is the tested one and the
farthest-contact threshold omits the mate difference. -/
noncomputable section
namespace Reservations.Assembly.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Bands.Schedules Laminar Column
open SiteRequests Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {C : ChildTrees D} {i : Fin L.m} {g : ℝ}
  {a : Fin L.m → ℝ}

theorem assigned_residual (rx : RationalData x) (hi : highSingle L i)
    (hs : highSecond L i = false) (hc : highCount L i ≠ 0)
    (hd : (L.trial i).z < mateDifference x (L.step i)) :
    residualContact L rx i ≤ 0.280 := by
  have no : ¬usesLarge L rx i := fun h => hd.not_ge h.2.2.2.2.2
  rw [residualContact,ite_eq_right hc,ite_eq_right no,highAssignedExtra,Sites.High.assignedExtra,hs]
  have hm := mul_le_mul_of_nonneg_right rates.2.1 (sub_nonneg.mpr (rate_ceiling L i))
  have hr : (Sites.γ:ℝ) = (gamma:ℝ) := rfl
  by_cases low : highLower L rx i = true
  · simp only [upperExtra,hs,low,Bool.false_eq_true,ite_false,ite_true,Rat.cast_add,
      Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,hr,exactRate_cast,
      show ((2:ℚ):ℝ) = 2 by norm_num,show ((0.12:ℚ):ℝ) = 0.12 by norm_num]
    linarith only [hm,hi.1,rates.2.2.2.2.2.1]
  have hz : 0.5 < (L.trial i).z := by
    have h : (0.5:ℚ) < exactRate L rx i := not_le.mp (fun h => low (decide_eq_true h))
    have e := sc_lt h
    rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num] at e
    exact e
  have hy := sc_le (by decide +kernel : gamma*y/2 ≤ 7/100)
  push_cast at hy
  simp only [low,Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_one,hr,exactRate_cast,show ((2:ℚ):ℝ) = 2 by norm_num]
  linarith only [hm,hz,hy,upperExtra_bound L rx i]

theorem far_large_zero (ha : FarDirections L a) (h : needsFar L i)
    (hl : large L i) :
    0.48*(1-(L.trial i).z) ≤ (d:ℝ)*shortLoss L i + (gamma:ℝ)*laterFund L i + (gamma:ℝ)*a i := by
  have small : smallerEnd L i = (L.step i).U := by
    have hn := smaller_ne_larger L i
    rw [show largerEnd L i = (L.step i).V from hl] at hn
    unfold smallerEnd at hn ⊢
    split
    · rfl
    next e => exact (hn (ite_eq_right e)).elim
  have hq := rates.2.2.1
  have hs := mul_le_mul_of_nonneg_right hq (shortLoss_nn L i)
  by_cases ht : shortLoss L i ≤ (theta:ℝ)
  · have ht' : farThreshold L i = shortLoss L i := by rw [farThreshold,ite_eq_left small]
    have hp := (ha i).2.2 h (ht'.trans_le ht)
    rw [ht'] at hp
    linarith only [mul_le_mul_of_nonneg_left hp gamma_nn,hs,
      mul_le_mul_of_nonneg_right rates.1 (sub_nonneg.mpr (rate_ceiling L i)),
      mul_le_mul_of_nonneg_right rates.2.1 (shortLoss_nn L i),shortLoss_nn L i]
  linarith only [hs,ht,rates.2.2.2.2.1,h.1.1,rates.2.2.2.2.2.1,
    mul_nonneg gamma_nn (ha i).1,mul_nonneg gamma_nn (laterFund_nn L i h.2.2.1)]

theorem primary_pos (ha : FarDirections L a) (hi : highSingle L i)
    (hs : highSecond L i = false) (hd : (L.trial i).z < mateDifference x (L.step i))
    (hm : silent L i) (he : eligible L C i g)
    (hp : (L.step i).increase (L.site i) = 0) (hD : 0 < (L.localPlan (L.site i)).D)
    (heasy : ¬(¬large L i ∧ (L.trial i).z ≤ 0.260))
    (hadv : -0.170 ≤ allowance L rx i)
    (hadv' : 0.260 ≤ (L.trial i).z → 0 ≤ allowance L rx i) :
    Mate.need L rx i + (gamma:ℝ)*g ≤ funds L i + allowance L rx i + (gamma:ℝ)*(a i) := by
  have spend := primary_spend L rx i hs hp hD
  rw [highSurplus] at spend
  have common : 0 ≤ highCommon L rx i := by
    rw [high_common_eq,hs,ite_eq_right Bool.false_ne_true]
    exact highJ_nonnegative L i hi
  unfold funds
  by_cases hl : large L i
  · rw [farLoss_eq] at spend
    have hm0 := (L.localPlan (L.site i)).mateDifference_nn (L.in_plan i)
    have margin : 1.883*(L.trial i).z + (gamma:ℝ)*g ≤
        (d:ℝ)*mateDifference x (L.step i) := by
      linarith only [mul_le_mul_of_nonneg_right rates.2.2.1 hm0,
        mul_le_mul_of_nonneg_right rates.2.1 he.1,he.2.2.1,he.1]
    by_cases hc : highCount L i = 0
    · have hfar := far_large_zero ha ⟨hi,hs,hp,hD,hc⟩ hl
      linarith only [spend,common,hfar,margin,hadv,hi.1,rates.2.2.2.2.2.1,
        first_charge rx hi hs hd]
    have n := assigned_residual rx hi hs hc hd
    rw [Mate.need]
    linarith only [spend,margin,hadv,n,hi.1,rates.2.2.2.2.2.1,
      mul_nonneg gamma_nn (ha i).1,mul_nonneg gamma_nn (laterFund_nn L i hp),
      mul_le_mul_of_nonneg_right rates.2.2.1 (shortLoss_nn L i),shortLoss_nn L i]
  have far : needsFar L i := ⟨hi,hs,hp,hD,hm (small_mate hl)⟩
  have extra := hadv' (not_le.mp (fun hz => heasy ⟨hl,hz⟩)).le
  linarith only [spend,common,extra,(far_payment L ha far).2 hd.le,
    first_paid_small rx hi hs hd hm he hl]

end Reservations.Assembly.Mate
#print axioms Reservations.Assembly.Mate.primary_pos
