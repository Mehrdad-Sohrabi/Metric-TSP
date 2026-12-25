import Reservations.SiteCountLarge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Scalar count and prior-incidence comparison from (pair:lower) -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 3100000
set_option maxRecDepth 6800

def countSaving (E : ℝ) := 0.079 - 0.4 * max 0 (2-E) - 0.2 * max 0 (E-2)

theorem count_constants : (gamma:ℝ) ≤ 0.5 ∧ (0.5:ℝ) ≤ (cQ:ℝ)*chi ∧
    2 ≤ (cQ:ℝ) ∧ (0.244:ℝ) ≤ fH ∧ (y:ℝ) ≤ 0.283 ∧ (0.365:ℝ) ≤ Column.theta := by
  norm_num [gamma,Column.J,Column.p,Column.t,mu,rho,cQ,chi,fH,y,Column.theta]

theorem count_jump {z : ℝ} (hz : z ≤ 0.260) : z < 1-thresholdQ := by
  change z < 1-(Column.theta:ℝ)
  exact hz.trans_lt (by norm_num [Column.theta])

theorem count_rate {z : ℝ} (hz : (fH:ℝ) ≤ z) (ht : z ≤ 0.260) :
    let A := (cQ:ℝ)*Incidence.alpha thresholdQ z
    0.36 ≤ A ∧ A ≤ 0.5 ∧ (cQ:ℝ)*(oddsQ*z) = A*(1-z) := by
  have hc := small_price_facts.2.2.2.1
  have h1 : z < 1 := by linarith only [ht]
  have hq : 0 ≤ oddsQ := Incidence.odds_nonneg Incidence.paperPolicy.theta_nn
    Incidence.paperPolicy.theta_lt
  have hb : Incidence.alpha thresholdQ z = oddsQ*z/(1-z) := by
    rw [Incidence.alpha,ite_eq_right h1.ne,min_eq_right]
    · rfl
    rw [div_le_iff₀ (sub_pos.mpr h1),Incidence.odds,div_mul_eq_mul_div,
      div_le_iff₀ (sub_pos.mpr Incidence.paperPolicy.theta_lt)]
    linarith only [count_jump ht]
  have hlow : 0.36*(1-(fH:ℝ)) ≤ (cQ:ℝ)*(oddsQ*fH) := by
    change _ ≤ (cQ:ℝ)*(((Column.theta:ℝ)/(1-Column.theta))*fH)
    norm_num [Column.theta,fH,cQ]
  have hhigh : (cQ:ℝ)*(oddsQ*0.260) ≤ 0.5*(1-0.260) := by
    change (cQ:ℝ)*(((Column.theta:ℝ)/(1-Column.theta))*0.260) ≤ _
    norm_num [Column.theta,cQ]
  dsimp only
  rw [hb,← mul_div_assoc]
  refine ⟨(le_div_iff₀ (sub_pos.mpr h1)).mpr ?_,
    (div_le_iff₀ (sub_pos.mpr h1)).mpr ?_,(div_mul_cancel₀ _ (sub_pos.mpr h1).ne').symm⟩
  · linarith only [hz,hlow,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hq) hc]
  linarith only [ht,hhigh,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hq) hc]

theorem count_few {A z E j : ℝ} (hz : 0.244 ≤ z) (hA : 0.36 ≤ A)
    (hL : (Sites.c:ℝ) ≤ A) (hU : A ≤ (cQ:ℝ)*chi) (hj : 0 ≤ j) :
    countSaving E ≤ max 0 (A*(5*z+E-3-j)+(A-(Sites.c:ℝ))*j +
      (cQ:ℝ)*chi*max 0 (j-max 0 (E-2))) := by
  have h0 := le_max_left (0:ℝ) (2-E)
  have h1 := le_max_right (0:ℝ) (2-E)
  have h2 := le_max_left (0:ℝ) (E-2)
  have hx : 2 - max 0 (2-E) ≤ E-max 0 (E-2) := by
    rcases le_total E 2 with he|he
    · rw [max_eq_left (sub_nonpos.mpr he)]
      linarith only [h1]
    rw [max_eq_right (sub_nonneg.mpr he)]
    linarith only [h0]
  have ha : 0 ≤ A := by linarith only [hA]
  have hb := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (j-max 0 (E-2))) ha
  have hc := mul_le_mul_of_nonneg_right hU (le_max_left (0:ℝ) (j-max 0 (E-2)))
  have hd := mul_le_mul_of_nonneg_right hL hj
  rw [countSaving]
  by_cases hp : 0 ≤ 5*z+E-3-max 0 (E-2)
  · refine le_trans ?_ (le_max_right ..)
    linarith only [hz,h0,h2,hx,hb,hc,hd,mul_le_mul_of_nonneg_right hA hp]
  exact le_trans (by linarith only [hz,h0,h2,hx,hp]) (le_max_left ..)

theorem count_many {N z E j Y : ℝ} (hn : 5 ≤ N) (hz : z ≤ 0.260) (hj : 0 ≤ j)
    (hy : Y = N*(1-z)-(1+z+E-j)) : countSaving E ≤ 0.2*Y := by
  rw [countSaving]
  have hu : 0 ≤ 1-z := by linarith only [hz]
  linarith only [hy,hz,hj,mul_le_mul_of_nonneg_right hn hu,le_max_left (0:ℝ) (2-E),
    le_max_right (0:ℝ) (E-2)]

theorem count_large_save {z E j I T p A : ℝ} {N : ℕ}
    (hz : (fH:ℝ) ≤ z) (ht : z ≤ 0.260) (hj : 0 ≤ j) (hy : j ≤ (y:ℝ)) (he : 0 ≤ E)
    (ha : A = (cQ:ℝ)*Incidence.alpha thresholdQ z) (hc : (Sites.c:ℝ) ≤ A)
    (hp : 0 ≤ p) (ho : N ≠ 0 → 1-z ≤ p+T)
    (hT : 0 ≤ T) (hI : I+T ≤ (N:ℝ)*(oddsQ*z))
    (hY : (N:ℝ)*(1-z)-(1+z+E-j) ≤ T) :
    countSaving E ≤ A*(1+z+E) - (Sites.c:ℝ)*j - (cQ:ℝ)*I +
      (gamma:ℝ)*p - (gamma:ℝ)*(1-z) + (cQ:ℝ)*chi*max 0 (j-max 0 (E-2)) := by
  obtain ⟨hγ,hχ,hQ,hf,hsmall,_⟩ := count_constants
  have hA := count_rate hz ht
  change 0.36 ≤ (cQ:ℝ)*Incidence.alpha thresholdQ z ∧ _ at hA
  rw [← ha] at hA
  obtain ⟨h0,h1,h2⟩ := hA
  have hz' := hf.trans hz
  have hcnn := small_price_facts.2.2.2.1
  have hcap := mul_le_mul_of_nonneg_left hI hcnn
  have hprice := congrArg (fun u : ℝ => (N:ℝ)*u) h2
  have hk := mul_nonneg (sub_nonneg.mpr hc) hj
  have hv := mul_nonneg (show 0 ≤ (cQ:ℝ)*chi by linarith only [hχ])
    (le_max_left (0:ℝ) (j-max 0 (E-2)))
  by_cases hn : N = 0
  · rw [hn,Nat.cast_zero,zero_mul] at hI
    have hi := mul_nonpos_of_nonneg_of_nonpos hcnn (show I ≤ 0 by linarith only [hI,hT])
    have hx : 0 ≤ 1+z+E-j := by linarith only [he,hz',hy,hsmall]
    rw [countSaving]
    linarith only [hz',hγ,he,hy,hsmall,hi,hk,hv,mul_nonneg gamma_nn hp,
      mul_nonneg gamma_nn (show 0 ≤ z by linarith only [hz']),
      mul_le_mul_of_nonneg_right h0 hx,le_max_left (0:ℝ) (2-E),le_max_right (0:ℝ) (2-E),
      le_max_left (0:ℝ) (E-2)]
  let Y := (N:ℝ)*(1-z)-(1+z+E-j)
  have hh : -A*Y + ((cQ:ℝ)-gamma)*T ≤
      A*(1+z+E-j)-(cQ:ℝ)*I+(gamma:ℝ)*p-(gamma:ℝ)*(1-z) := by
    unfold Y
    linarith only [hprice,hcap,mul_le_mul_of_nonneg_left (ho hn) gamma_nn]
  have hn0 : 0 ≤ A := by linarith only [h0]
  have ht' := mul_nonneg (show 0 ≤ (cQ:ℝ)-gamma-A by linarith only [hγ,hQ,h1]) hT
  have hbase := mul_le_mul_of_nonneg_left hY hn0
  by_cases hm : N ≤ 4
  · refine (count_few hz' h0 hc (h1.trans hχ) hj).trans (max_le ?_ ?_)
    · unfold Y at hh
      linarith only [hh,hk,hv,ht',hbase]
    have h4 : (N:ℝ) ≤ 4 := by exact_mod_cast hm
    have hl := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1-z by linarith only [ht])
    unfold Y at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hl hn0,mul_nonneg
      (show 0 ≤ (cQ:ℝ)-gamma by linarith only [hγ,hQ]) hT]
  have h5 : (5:ℝ) ≤ N := by exact_mod_cast (by omega : 5 ≤ N)
  have hb := mul_nonneg (show 0 ≤ (cQ:ℝ)-gamma-A-0.2 by linarith only [hγ,hQ,h1]) hT
  refine (count_many h5 ht hj (Y := Y) rfl).trans ?_
  unfold Y at hh ⊢
  linarith only [hh,hk,hv,hb,hbase,hY]

end Reservations.Assembly
