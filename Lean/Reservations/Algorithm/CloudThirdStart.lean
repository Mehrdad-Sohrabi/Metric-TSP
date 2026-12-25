import CloudThirdCertificate

/-! Initial joint prices of the one-sided process. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def fairPart (a : A) (w : ℝ) := w*(7/12 + D.c a/12)

def shiftedJointMean (j : J) (h : Hint J) (w r t L : ℝ) :=
  D.slotCharge j r t * ((1+D.c (D.mark j))/2) +
    (w - 2 * factor h * D.slotCharge j r t) * L

variable (j : J) {h : Hint J} {L : ℝ}

theorem fair_slot (hh : D.Distinct) (hc : D.Coordinates) (b : Bool) (r : ℝ) :
    max r 0*(7/12-D.bias j*(1+D.c (D.mark j))/24) + min r 0*(7/12) ≤
      D.fairPart (D.value j b) r := by
  have he : D.c (D.value j b) = -D.bias j/2 * (1+D.c (D.mark j)) := D.coeff_slot D.bias j b
  have hm := (D.slot_character_bounds hh hc j b).2
  have hn : D.c (D.value j b) ≤ 0 :=
    hm.trans (by norm_num [sig])
  have ht := mul_nonneg_of_nonpos_of_nonpos (min_le_right r 0) hn
  have hr := congrArg (· * (7/12+D.c (D.value j b)/12)) (max_add_min r 0)
  unfold fairPart
  linarith only [hr,ht,congrArg (max r 0 * ·) he]

theorem mean_price (hh : D.Distinct) (hc : D.Coordinates)
    (hw : D.Within j L) (ha : D.advised j h) (w r t : ℝ) :
    D.thirdPrice j w r t ≤ D.fairPart (D.mark j) w + D.fairPart (D.value j true) r +
      D.fairPart (D.value j false) t - 2/3 * D.shiftedJointMean j h w r t L := by
  obtain ⟨ha₁,ha₂⟩ := D.budgeted hh hc hw ha
  have ha₀ : -D.capL j ≤ D.debitAt j L := by
    unfold debitAt
    linarith only [(D.mark_bounds hh hc j).2,hw.1]
  let s := max r 0 + max t 0
  have h₁ : (2*w-s)*D.debitAt j L ≤
      (2*w-s)*D.markCap j + (s-2*w)*D.delta j (D.markCap j) w s := by
    rw [delta]
    split
    next hlo => linarith only [mul_le_mul_of_nonneg_left ha₀ (sub_nonneg.mpr hlo.le)]
    next hhi => linarith only [mul_le_mul_of_nonneg_left ha₁ (sub_nonneg.mpr (le_of_not_gt hhi))]
  have h₂ := mul_le_mul_of_nonneg_left ha₂
    (show 0 ≤ s from add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hr := D.fair_slot j hh hc true r
  have ht := D.fair_slot j hh hc false t
  unfold thirdPrice shiftedJointMean slotCharge
  rw [fairPart]
  unfold pairAt at h₂
  unfold s debitAt at h₁ h₂
  linarith only [h₁,h₂,hr,ht]

theorem joint_initial (hh : D.Distinct) (hc : D.Coordinates)
    (ha : D.advised j h) (w r t : ℝ) (hw : 0 ≤ w) :
    ∃ L, D.Within j L ∧ D.jointLoss 0 0 (fun _ => false) j h w r t ≤
      D.shiftedJointMean j h w r t L + tailCost*(|w|+|r|+|t|) := by
  have hn : ¬D.Below 0 (D.mark j) := by
    obtain ⟨k,ht⟩ := hc _ (hh.nz j)
    exact fun hl => (Nat.not_lt_zero _ (D.lower_top ht hl))
  rw [jointLoss,ite_eq_right (Nat.not_lt_zero _),ite_eq_right hn,earlyLoss,
    D.rebate_start _ _ ha,mul_zero,add_zero]
  let c := D.slotCharge j r t
  have h₀ : 0 ≤ c := D.slotCharge_nonneg j r t
  have h₁ : c ≤ |r|+|t| := by
    have e₁ : max r 0 ≤ |r| := max_le (le_abs_self _) (abs_nonneg _)
    have e₂ : max t 0 ≤ |t| := max_le (le_abs_self _) (abs_nonneg _)
    have e₃ := mul_nonneg (D.bias_range j).1
      (add_nonneg (le_max_right r 0) (le_max_right t 0))
    unfold c slotCharge
    linarith only [e₁,e₂,e₃,abs_nonneg r,abs_nonneg t]
  have H := D.indicator_start hc [j]
  simp only [event,one_mul,D.miss_mean] at H
  change _ ≤ (1 + D.c (D.mark j))/2 + tailCost at H
  have hm := mul_le_mul_of_nonneg_left H h₀
  have ht : 0 ≤ tailCost := by norm_num [tailCost]
  have hs := mul_le_mul_of_nonneg_left h₁ ht
  rw [abs_of_nonneg hw]
  by_cases hi : 0 ≤ w - 2*factor h*c
  · let L := max 0 (4*D.collapseThird 0 0 (fun _ => false) 3 [j] (D.mark j)-tailCost)/4
    have hv : D.Within j L := by
      refine ⟨div_nonneg (le_max_left _ _) (by norm_num),?_⟩
      dsimp only [L]
      linarith
    refine ⟨L,hv,?_⟩
    have hg : D.collapseThird 0 0 (fun _ => false) 3 [j] (D.mark j) ≤ L + tailCost := by
      dsimp only [L]
      linarith only [le_max_right (0:ℝ)
        (4*D.collapseThird 0 0 (fun _ => false) 3 [j] (D.mark j)-tailCost),ht]
    have hq := mul_le_mul_of_nonneg_left hg hi
    have hp := mul_nonneg (mul_nonneg (show 0 ≤ factor h by linarith only [factor_ge h]) h₀) ht
    rw [residual,max_eq_left hi,shiftedJointMean]
    dsimp only [c] at hm hs hq hp
    linarith only [hm,hs,hq,hp]
  refine ⟨0,⟨le_rfl,by rw [mul_zero]; exact le_max_left _ _⟩,?_⟩
  rw [residual,max_eq_right (le_of_not_ge hi),zero_mul,add_zero,shiftedJointMean,mul_zero,add_zero]
  dsimp only [c] at hm hs
  linarith only [hm,hs,mul_nonneg ht hw]
end Reservations.Selection.System
#print axioms Reservations.Selection.System.mean_price
