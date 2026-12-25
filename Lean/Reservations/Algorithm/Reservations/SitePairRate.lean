import Reservations.SitePairBonus
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Assignment-count comparison using the chosen mate volume, §12

For no small assignment use the capped head table at target 1−z.
At counts one and two the full table uses u₀+1−z. The actual mate
portion loses at most b+(pairPortion L rx i (smallerEnd L i)), paid once from the primary incidence budget.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 3100000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def mateGain (i : Fin L.m) (p : ℝ) : ℝ :=
  if highCount L i = 0 then
    activeGain (Sites.cappedCoeff (exactSmall L rx i)) (smallEx L i) (pairPortion L rx i (smallerEnd L i))
  else if highCount L i ≤ 2 then
    activeGain (Sites.Low.coeff (exactSmall L rx i)) (smallEx L i) (p + (pairPortion L rx i (smallerEnd L i)))
  else 0

theorem mate_parameters {i : Fin L.m} (hi : upperPair L rx i) :
    0 ≤ exactSmall L rx i ∧ exactSmall L rx i ≤ Sites.y ∧
    ((1-exactRate L rx i : ℚ):ℝ)-shortLoss L i ≤ (pairPortion L rx i (smallerEnd L i)) ∧
    (pairPortion L rx i (smallerEnd L i)) ≤ ((1-exactRate L rx i : ℚ):ℝ) := by
  have hj : 0 ≤ exactSmall L rx i := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_zero,exactSmall_cast]
    exact high_small_nn L i
  have hy : exactSmall L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactSmall_cast]
    exact high_small_bound L i
  rw [pairPortion,ite_eq_left ⟨hi,rfl⟩,Rat.cast_sub,Rat.cast_one,exactRate_cast]
  exact ⟨hj,hy,le_max_right ..,max_le (sub_nonneg.mpr (rate_ceiling L i))
    (sub_le_self _ (shortLoss_nn L i))⟩

theorem mate_no_assignment {i : Fin L.m} (hi : upperPair L rx i) (p : ℝ)
    (hk : highCount L i = 0) :
    highZeroExtra L rx i - (Sites.T:ℝ)*smallEx L i ≤
      (gamma:ℝ)*(1-(L.trial i).z) + (gamma:ℝ)*(pairPortion L rx i (smallerEnd L i))/2 + (gamma:ℝ)*shortLoss L i +
      (gamma:ℝ)/2*Column.phi*smallEx L i + mateGain L rx i p := by
  obtain ⟨hj,_,hl,hh⟩ := mate_parameters L rx hi
  have hc := capped_mate hj hl hh
  let G := Sites.capped (gamma*(1-exactRate L rx i)/2)
  have he : highZeroExtra L rx i = 3*((gamma:ℝ)*(1-(L.trial i).z)/2) + (G:ℝ) := by
    simp only [highZeroExtra,Sites.High.zeroExtra,hi.2.2.1,hi.2.1,Bool.false_eq_true,
      ite_false,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_one,
      show ((2:ℚ):ℝ) = 2 by norm_num,show ((3:ℚ):ℝ) = 3 by norm_num,exactRate_cast,
      show Sites.γ = gamma from rfl]
    rfl
  rw [he,mateGain,ite_eq_left hk]
  rw [exactSmall_cast,Rat.cast_sub,Rat.cast_one,exactRate_cast] at hc
  unfold G; linarith only [hc]

theorem mate_full {i : Fin L.m} (hi : upperPair L rx i) {p : ℝ} (hp : HighOfferAt L i p)
    (hk : highCount L i ≠ 0) (h2 : highCount L i ≤ 2) :
    highMiddle L rx i - (Sites.T:ℝ)*smallEx L i - (gamma:ℝ)*((Sites.U:ℝ)-p)/2 +
      (gamma:ℝ)*(1-(L.trial i).z)/2 ≤ (gamma:ℝ)*(pairPortion L rx i (smallerEnd L i))/2 + (gamma:ℝ)*shortLoss L i +
        (gamma:ℝ)/2*Column.phi*smallEx L i + mateGain L rx i p := by
  obtain ⟨hj,hy,hl,hh⟩ := mate_parameters L rx hi
  have hc := full_mate hj hy (small_offer_bounds L hp).2 hl hh
  have he : highMiddle L rx i = (Sites.Fh Sites.T (Sites.U+(1-exactRate L rx i)):ℝ) := by
    simp only [highMiddle,Sites.High.middle,hi.2.2.1,hi.2.1,Bool.false_eq_true,ite_false,
      add_sub_assoc]
  rw [he,mateGain,ite_eq_right hk,ite_eq_left h2]
  rw [exactSmall_cast,Rat.cast_sub,Rat.cast_one,exactRate_cast] at hc
  exact hc

theorem pair_small_price {a : Fin L.m → ℝ} (ha : FarDirections L a)
    {i : Fin L.m} (hi : upperPair L rx i) {p : ℝ} (hp : HighOfferAt L i p) :
    lowerSmallRow L rx i p ≤ (Sites.r:ℝ)*p + assignedA L i + (gamma:ℝ)*a i +
      (highSurplus L rx i - highOutstanding L rx i) + (gamma:ℝ)*(pairPortion L rx i (smallerEnd L i))/2 +
      (gamma:ℝ)/2*Column.phi*smallEx L i + mateGain L rx i p := by
  have hn : ¬ usesLarge L rx i := fun h => Bool.false_ne_true (hi.2.1.symm.trans h.2.1)
  have hl : ¬ firstLower L rx i := fun h => Bool.false_ne_true (hi.2.1.symm.trans h.1)
  have h0 := hi.2.2.2.1
  have hd := hi.2.2.2.2.1
  have hs := primary_spend L rx i hi.2.2.1 h0 hd
  rw [lowerSmallRow,ite_eq_right hn,ite_eq_right hl,highSmallRow,assignedA]
  by_cases hk : highCount L i = 0
  · have hf := (far_payment L ha (i := i) ⟨hi.1,hi.2.2.1,h0,hd,hk⟩).1
    have hr : (0:ℝ) ≤ Sites.r := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.r)
    rw [ite_eq_left hk,ite_eq_left hk]
    linarith only [hs,hf,mate_no_assignment L rx hi p hk,
      mul_nonneg hr (small_offer_bounds L hp).1]
  have hg := primary_far_spend L rx i hi.2.2.1 h0 hd
  have ht := mul_nonneg gamma_nn (laterFund_nn L i h0)
  have hw := mul_nonneg gamma_nn (ha i).1
  have he : highAssignedExtra L rx i = (gamma:ℝ)*(1-(L.trial i).z)/2 := by
    simp only [highAssignedExtra,Sites.High.assignedExtra,hi.2.2.1,hi.2.1,Bool.false_eq_true,
      ite_false,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_one,
      show ((2:ℚ):ℝ) = 2 by norm_num,exactRate_cast,show Sites.γ = gamma from rfl]
  rw [ite_eq_right hk,ite_eq_right hk,he]
  by_cases h2 : highCount L i ≤ 2
  · rw [ite_eq_left h2]
    obtain ⟨hc,hU,_⟩ := small_price_facts
    have hb := mate_full L rx hi hp hk h2
    split <;> linarith only [hb,hg,ht,hw,farLoss_nn L i,mul_nonneg hc hU]
  rw [ite_eq_right h2,mateGain,ite_eq_right hk,ite_eq_right h2]
  have hh := (mate_parameters L rx hi).2.2.1
  rw [Rat.cast_sub,Rat.cast_one,exactRate_cast] at hh
  have hφ : 0 ≤ (gamma:ℝ)/2*Column.phi*smallEx L i :=
    mul_nonneg (mul_nonneg (div_nonneg gamma_nn (by norm_num))
      (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.phi))) (high_small_nn L i)
  linarith only [hg,ht,hw,farLoss_nn L i,hφ,mul_le_mul_of_nonneg_left hh gamma_nn,
    mul_nonneg gamma_nn (shortLoss_nn L i)]

end Reservations.Assembly
