import Reservations.JointSpokeAmounts
import Reservations.SiteSpokeMargin
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The component charge in (S7)

At two or more components the credit at the second component pays
for the first omitted attachment and the extra 0.367. Every later
one costs less than R−0.073. The branch with fewer than two
components pays only for actual use of the large-member allowance.
-/
noncomputable section
namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500

def omitted (q : ℕ) :=
  2.70*(1+(Column.u:ℝ))*(Spokes.meanHeight/0.734*(if 2 ≤ q then 0.367 else 0) +
    Spokes.meanHeight*max 0 ((q:ℝ)-1))

theorem omitted_zero (q : ℕ) (h : ¬ 2 ≤ q) : omitted q = 0 := by
  have hq : (q:ℝ) ≤ 1 := by exact_mod_cast (by omega : q ≤ 1)
  rw [omitted,ite_eq_right h,max_eq_left (sub_nonpos.mpr hq)]
  ring

theorem omitted_many (q : ℕ) (h : 2 ≤ q) :
    omitted q ≤ (Sites.omittedCost:ℝ) + ((q:ℝ)-2)*((Column.R:ℝ)-0.073) := by
  have hq : (2:ℝ) ≤ q := by exact_mod_cast h
  have hp : Spokes.meanHeight ≤ 0.07204 := upper_height.trans (by norm_num)
  have hb : 2.70*(1+(Column.u:ℝ))*0.07204 ≤ (Column.R:ℝ)-0.073 := by
    norm_num [Column.R,Column.B,Column.f,Column.zeta,Column.mu,Column.rho,Column.v,Column.u]
  have hk : (Sites.omittedCost:ℝ) =
      (1+(Column.u:ℝ))*2.70*(0.07204+0.367*Sites.hbarMax/0.734) := by
    norm_num [Sites.omittedCost,Sites.u,Sites.lambdaS,Sites.hMax,Sites.k,Column.u]
  have hu : 0 ≤ 2.70*(1+(Column.u:ℝ)) := by norm_num [Column.u]
  have he := mul_le_mul_of_nonneg_left mean_range.2 hu
  have ht := mul_le_mul_of_nonneg_left hp hu
  have hg := mul_le_mul_of_nonneg_left (ht.trans hb) (sub_nonneg.mpr hq)
  rw [omitted,ite_eq_left h,max_eq_right (by linarith : 0 ≤ (q:ℝ)-1),hk]
  norm_num at he ht hg ⊢
  linarith only [he,ht,hg]

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx) (rx : RationalData x)

theorem omitted_term (i : Fin L.m) :
    Spokes.s7 L (L.price i) (highLargeInc L) i =
      L.price i * (face (L.trial i).z (highLargeInc L i) -
        omitted ((L.step i).increase (L.site i))) := by
  unfold Spokes.s7 Spokes.scale Spokes.Rows.toll Realized.componentFee omitted face
  ring

theorem charge_bound (i : Fin L.m) (h : highSingle L i)
    (full : (L.localPlan (L.site i)).Full) (hz : 0.61 ≤ (L.trial i).z) :
    spokeCharge L rx i + omitted ((L.step i).increase (L.site i)) ≤
      min (highUnused L rx i) (debit L i) := by
  have hn := highUnused_nn L rx i h full
  have hd : 0 ≤ largeLimit L i := by
    have z := sub_nonneg.mpr (rate_ceiling L i)
    unfold largeLimit
    exact add_nonneg (by norm_num [Column.theta,Column.gamma,Column.J,Column.p,
      Column.mu,Column.rho,Column.t]) (mul_nonneg (by norm_num) z)
  have eq : debit L i = if highSecond L i then largeLimit L i else 0 := rfl
  rw [spokeCharge,eq]
  split
  · next hq =>
    have hq' := omitted_many _ hq
    apply le_trans (b := (0:ℝ))
    · linarith only [hq']
    exact le_min hn (by split <;> first | exact hd | exact le_rfl)
  · next hq =>
    rw [omitted_zero _ hq,add_zero]
    split
    · exact le_rfl
    · exact le_min hn le_rfl

theorem selected (i : Fin L.m) (h : highSingle L i) (full : (L.localPlan (L.site i)).Full)
    (hz : 0.61 ≤ (L.trial i).z) (pos : 0 < highImprovement L rx i) :
    L.price i * (highImprovement L rx i - highUnused L rx i + spokeCharge L rx i) ≤
      Spokes.s7 L (L.price i) (highLargeInc L) i := by
  rw [omitted_term]
  apply mul_le_mul_of_nonneg_left _ (sitePrice_nonneg L i)
  linarith only [credit_at L rx i h hz pos,charge_bound L rx i h full hz]

#print axioms selected
end Reservations.Assembly.Discount
