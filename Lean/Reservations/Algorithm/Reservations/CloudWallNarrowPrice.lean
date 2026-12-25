import Reservations.CloudWallNarrow
import Reservations.CloudWallMargin
import Reservations.CloudWallRelay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compare the mixed gain, including the effective selective debit,
against both alternatives in the middle pole estimate. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
open Reservations.Exterior.Controls.Region
open Finset TSPGap Exchange Admissible Trees
open scoped Classical
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500

theorem head_reverse : (Column.cStar:ℝ) ≤ 4.836 * headCoeff := by
  unfold headCoeff
  norm_num [Column.cStar,Column.cQ,Column.mu,Column.gamma,Column.rho,Column.p,Column.J,Column.t]

theorem cap_cover : (Column.cStar:ℝ)*(0.0339*0.366) ≤ headCoeff * 0.06035 := by
  linarith only [head_reverse,head_nn]

private theorem both_floors {e z : ℝ} {a : Prop} (he : 0.282999 ≤ e)
    (hi : e ≤ 0.312) (hz : 0 ≤ z) (yes : a → 0.335 < e+z) :
    let G := 1.44*(e-0.283)+0.6768*savingRate z a
    let T := 4.836 * targetFee e z a
    T ≤ G + 0.004+0.36*z ∧ T ≤ G - 0.0233+0.578*z := by
  dsimp only
  have h : targetFee e z a ≤ 0.0339*(e/2+z) := by
    unfold targetFee
    split
    · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith only [he,hz]
  by_cases short : z ≤ 0.115
  · rw [savingRate,ite_eq_left short]
    have sav := le_max_right 0 (min (0.214-1.85*z) (0.107-bRate z a))
    by_cases ha : a
    · have eq : bRate z a = 112*(0.156+z)/335 := by rw [bRate,cutAt,ite_eq_left ha];ring
      rcases le_total (0.214-1.85*z) (0.107-bRate z a) with r|r
      · rw [min_eq_left r] at sav ⊢
        constructor <;> linarith only [sav,h,he,hi,hz,short,yes ha]
      rw [min_eq_right r] at sav ⊢
      constructor <;> linarith only [eq,sav,h,he,hi,hz,short,yes ha]
    have eq : bRate z a = 112*(0.156+z)/290 := by rw [bRate,cutAt,ite_eq_right ha];ring
    rw [targetFee,ite_eq_right ha]
    rcases le_total (0.214-1.85*z) (0.107-bRate z a) with r|r
    · rw [min_eq_left r] at sav ⊢
      constructor <;> linarith only [sav,he,hi,hz,short]
    rw [min_eq_right r] at sav ⊢
    constructor <;> linarith only [eq,sav,he,hi,hz,short]
  constructor <;> linarith only [h,he,hi,short,saving_nn z a]

theorem narrow_price {e t z d : ℝ} {a : Prop} (he : 0.282999 ≤ e) (hi : e ≤ 0.312)
    (hz : 0 ≤ z) (ht : z ≤ t) (hu : t ≤ 0.287) (hd : d ≤ e/2)
    (yes : a → 0.335 < e+z) :
    headCoeff * D e ≤ headCoeff * min (firstPrice e t z) (raisedPrice e t z d) +
      (Column.cStar:ℝ) * narrowGain e z d a := by
  have hlo : 0.282 ≤ e := by linarith only [he]
  have hup : z ≤ 0.295 := by linarith only [ht,hu]
  have p := first_lower hlo hi hz ht hu
  have q := raised_lower hlo (by linarith only [hi]) hz ht hu hd
  obtain ⟨bp,bq⟩ := both_floors he hi hz yes
  have g := basic_floor (e:=e) (d:=d) hup a
  have h := le_max_right 0 (e-0.283)
  have final : D e + 4.836 * targetFee e z a - 4.8 * basicGain e z d a ≤
      min (firstPrice e t z) (raisedPrice e t z d) := by
    refine le_min ?_ ?_
    · linarith only [p,bp,g,h,hd]
    linarith only [q,bq,g,h,hd,sq_nonneg (e-0.282),ht,hlo]
  unfold narrowGain
  linarith only [mul_le_mul_of_nonneg_left final head_nn,
    mul_le_mul_of_nonneg_right head_reverse (target_bounds (by linarith only [he] : 0 ≤ e) hz a).1,
    mul_le_mul_of_nonneg_right head_exchange (basic_nn hup hd a)]

variable {n : ℕ} {x : Vec (n+1)} {P I C U V W : Shore (n+1)}
  (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))

theorem narrow_middle_payment (hμ : IsMaxEntropyLimit μ)
    (G : Domain x (Fin.last n) P I U V) {u t z : ℝ} {a : Prop}
    (lo : 0.282999 ≤ ex x P) (hi : ex x P ≤ 0.312)
    (hu : u = 1/2-t+z) (hz : z = reserve x P U V + fees x P U V)
    (hz₀ : 0 ≤ z) (ht : z ≤ t) (ht' : t ≤ 0.287) (highShare : 0.26 ≤ u)
    (cases : witnessI x P I C U V u ∨ witnessY x P I U V u)
    (hw : W ⊆ P) (wu : Disjoint W U) (wv : Disjoint W V)
    (yes : a → 0.335 < ex x P + z) :
    headCoeff * (D (ex x P) - t) ≤
      headCoeff * ((Column.K:ℝ) * expected hx μ P I C U V + pairSum x P (I \ C)) +
      (Column.cStar:ℝ) * narrowGain (ex x P) z (outerLoss μ P W) a := by
  obtain ⟨_,cap,bound⟩ := narrow_enhanced hx μ hμ G (by linarith only [lo]) hu hz ht ht'
    highShare cases hw wu wv
  linarith only [narrow_price lo hi hz₀ ht ht' cap yes,mul_le_mul_of_nonneg_left bound head_nn]

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.narrow_middle_payment
