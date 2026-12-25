import Reservations.CloudWallEnhanced
import Reservations.CloudWallPolynomial
import Reservations.CloudWallRevenue
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Upper middle interval. The off-pole loss is the same in the weighted exterior price and in the pole comparison. Their sum pays the full target surcharge. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

open Reservations.Exterior.Controls.Region (retainedGain)
open Finset TSPGap Exchange Admissible Trees

theorem mixed_scalar_payment {e t z d S : ℝ} (he : 0.312 ≤ e) (hi : e ≤ 0.4)
    (hz : 0 ≤ z) (ht : z ≤ t) (hu : t ≤ 0.227) (hd : d ≤ e/2)
    (cost : S ≤ 0.012543) (positive : S = 0 ∨ 0.335 < e+z) :
    S ≤ retainedGain e z d ∧
      D e ≤ min (priceI e t) (raisedPrice e t z d) + 4.8 * (retainedGain e z d-S) := by
  have height : 0.282 ≤ e := by linarith only [he]
  have g : 0.31*0.029*(2-2*z) + 0.31*1.546*(e-0.312) - 0.13*(e-0.31) + 0.45*(e/2-d) ≤
      retainedGain e z d := by
    unfold retainedGain
    linarith only [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2-2*z-1.546 by linarith only [ht,hu])]
  have pay : S ≤ retainedGain e z d := by linarith only [he,ht,hu,hd,g,cost]
  refine ⟨pay,?_⟩
  rw [← min_add_add_right]
  refine le_min ?_ ?_
  · have h : 0 ≤ priceI e t - D e - 0.0051 := by
      rcases le_total t 0.1135 with h|h
      · exact caseI_left height hi (hz.trans ht) h
      exact caseI_right height hi h hu
    linarith only [h,pay]
  have p := raised_lower height hi hz ht (by linarith only [hu]) hd
  have sq : 0.0009 ≤ (e-0.282)^2 := by nlinarith only [he]
  rcases positive with zero|high
  · linarith only [p,sq,g,hd,hz,ht,he,zero]
  linarith only [p,sq,g,hd,hz,ht,he,cost,high]

theorem head_exchange : 4.8 * headCoeff ≤ (Column.cStar:ℝ) := by
  unfold headCoeff
  norm_num [Column.cStar,Column.cQ,Column.mu,Column.gamma,Column.rho,Column.p,Column.J,Column.t]

variable {n : ℕ} {x : Vec (n+1)} {P I C U V W : Shore (n+1)}
  (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))

theorem upper_middle_payment (hμ : IsMaxEntropyLimit μ)
    (G : Domain x (Fin.last n) P I U V) {u t z S : ℝ}
    (lo : 0.312 ≤ ex x P) (hu : u = 1/2-t+z) (hz : z = reserve x P U V + fees x P U V)
    (hz₀ : 0 ≤ z) (ht : z ≤ t) (ht' : t ≤ 0.227)
    (cases : witnessI x P I C U V u ∨ witnessY x P I U V u)
    (hw : W ⊆ P) (wu : Disjoint W U) (wv : Disjoint W V)
    (cost : S ≤ 0.012543) (positive : S = 0 ∨ 0.335 < ex x P + z) :
    headCoeff * (D (ex x P) - t) + (Column.cStar:ℝ) * S ≤
      headCoeff * ((Column.K:ℝ) * expected hx μ P I C U V + pairSum x P (I \ C)) +
      (Column.cStar:ℝ) * retainedGain (ex x P) z (outerLoss μ P W) := by
  obtain ⟨_,cap,bound⟩ := enhanced_bound hx μ hμ G (by linarith only [lo]) hu hz ht ht' cases hw wu wv
  obtain ⟨paid,net⟩ := mixed_scalar_payment lo G.cap hz₀ ht ht' cap cost positive
  linarith only [mul_le_mul_of_nonneg_right head_exchange (sub_nonneg.mpr paid),
    mul_le_mul_of_nonneg_left bound head_nn,mul_le_mul_of_nonneg_left net head_nn]

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.mixed_scalar_payment
#print axioms Reservations.Exterior.Proposals.Small.Mid.upper_middle_payment
