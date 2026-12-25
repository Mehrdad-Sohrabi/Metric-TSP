import Reservations.CloudWallMargin

/-! If one off-pole child needs a selective payment, its price and its
incoming charge are multiplied by the same actual conditional mean. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset Score
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

def discount (b : ℝ) := (1-factor .mixed b)*min b 0.366

theorem discount_max (z : ℝ) : ω .mixed z ≤ min z 0.366 := by
  have h0 := Stage.price_le .combined z
  change ω .mixed z ≤ z at h0
  refine le_min h0 ?_
  rcases le_total z 0.366 with h|h
  · exact h0.trans h
  have h1 : τ z ≤ (1-z)*bStar := min_le_right _ _
  have h2 : min z (1-z) ≤ z := min_le_left _ _
  simp only [ω,ite_true]
  norm_num [bStar] at h1
  norm_num [splitWeight]
  linarith only [h,h1,h2]

theorem discount_point {z X : ℝ} (hx : 0 ≤ X) :
    reduced true z (ω .mixed z-discount z) X ≤ demand .mixed false z X := by
  have hp : price .mixed z X ≤ ω .mixed z := by
    have h1 : 0 ≤ (φ-1/2)*X := mul_nonneg (by norm_num [φ]) hx
    have h2 := mul_nonneg (j_nonneg z) (le_max_left 0 (X-pivot))
    have h3 : 0 ≤ chargeL .mixed z * max 0 (2*X-0.33) :=
      mul_nonneg (by unfold chargeL; split_ifs <;> norm_num) (le_max_left _ _)
    simp only [price,Ω]
    linarith only [h1,h2,h3]
  have hc : 0 ≤ capPrice .mixed z := by unfold capPrice; split_ifs <;> norm_num
  have h0 := mul_le_mul_of_nonneg_left (hp.trans (discount_max z))
    (sub_nonneg.mpr (factor_bounds z).2)
  have h : reduced true z (ω .mixed z-discount z) X =
      reduced true z (ω .mixed z) X - discount z := by unfold reduced; ring
  rw [h,reduced_true]
  simp only [demand,Bool.false_eq_true,ite_false,discount]
  linarith only [h0,mul_nonneg hc hx]

theorem discount_child {z u v E Y : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : 2*v ≤ E) (hx : v+u/2 ≤ maxX .mixed)
    (p : Payoff true 0.516 z (v+u/2) Y) :
    ω .mixed z - (costs true z u v E+discount z) ≤ 3/4*cr .mixed*z*Y := by
  rw [add_comm (costs _ _ _ _ _),← sub_sub]
  apply charged (by norm_num [Admissible]) hz hz' hu hv hv' (cr_pos _) (by norm_num [cr]) p
  intro j l r y y0 y1
  exact (discount_point y0).trans
    (mixed_scalar hz hz' y0 (y1.trans hx) (two:=false) (by simp [applies]) l r)

theorem cost_rest {b u v E : ℝ} (hb : b ≤ 1) (hu : 0 ≤ u) :
    s0*v ≤ costs true b u v E := by
  have s : 0 ≤ s0 := by norm_num [s0,φ]
  have c : 0 ≤ (Column.toll:ℝ) := by norm_num [Column.toll]
  have f : 0 ≤ (Column.fixed:ℝ) := by norm_num [Column.fixed]
  have d := (charge_bounds true b).1
  have w := sub_nonneg.mpr hb
  have g := j_nonneg b
  simp only [costs,fee,ite_true]
  split_ifs <;> rw [add_assoc,add_assoc,add_assoc] <;> apply le_add_of_nonneg_right <;> positivity

theorem offRate (z : ℝ) (a : Prop) : 0.29 ≤ cutAt a ∧ cutAt a ≤ 0.335 := by
  unfold cutAt
  split_ifs <;> norm_num

theorem b_bounds {z : ℝ} (hz : 0 ≤ z) (hi : z ≤ 0.115) (a : Prop) :
    0 ≤ bRate z a ∧ bRate z a ≤ 0.107 := by
  have p := (offRate z a).1
  unfold bRate
  exact ⟨div_nonneg (by linarith) (by linarith),
    (div_le_iff₀ (by linarith)).mpr (by linarith only [p,hi])⟩

def baseRate (z : ℝ) (a : Prop) := if z ≤ 0.115 then s0-0.107+bRate z a else s0

theorem base_bounds {z : ℝ} (hz : 0 ≤ z) (a : Prop) :
    0 ≤ baseRate z a ∧ baseRate z a ≤ s0 := by
  unfold baseRate
  have h : 0.107 ≤ s0 := by norm_num [s0,φ]
  split
  · rename_i small
    obtain ⟨p,q⟩ := b_bounds hz small a
    constructor <;> linarith
  exact ⟨by linarith,le_rfl⟩

private theorem disc_bound {b m e z D r : ℝ} {a : Prop}
    (he : 0 ≤ e) (hz : 0 ≤ z) (hd : 0 ≤ D) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : r*b = m) (hi : m ≤ e/2+z+D)
    (ha : 0.335 < b → a) : r*discount b ≤ targetFee e z a + 0.0339*D := by
  by_cases ba : 0.335 < b
  · have f := mul_le_mul_of_nonneg_right
      (show 1-factor .mixed b ≤ 0.0339 by linarith only [(factor_bounds b).1])
      (le_min hb (by norm_num : (0:ℝ) ≤ 0.366))
    rw [targetFee,ite_eq_left (ha ba)]
    unfold discount
    have h := mul_le_mul_of_nonneg_left f hr
    have g := mul_le_mul_of_nonneg_left (min_le_left b (0.366:ℝ)) hr
    have k := mul_le_mul_of_nonneg_left (min_le_right b (0.366:ℝ)) hr
    rcases le_total 0.366 (e/2+z) with u|u
    · rw [min_eq_left u];linarith only [h,k,hr',hd]
    rw [min_eq_right u];linarith only [h,g,hm,hi]
  have eq : discount b = 0 := by
    simp only [discount,factor,ite_true,ite_eq_left (le_of_not_gt ba),sub_self,zero_mul]
  rw [eq,mul_zero]
  exact add_nonneg (target_bounds he hz a).1 (by positivity)

private theorem incoming_bound {b m e z D r v : ℝ} {a : Prop}
    (he : e ≤ 0.312) (hz : 0 ≤ z) (hd : 0 ≤ D) (hb : cutAt a ≤ b)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : r*b = m) (hi : m ≤ e/2+z+D)
    (hv : 0 ≤ v) (hv' : 2*v ≤ e) :
    r*(s0*v) ≤ baseRate z a*v + 0.08*D := by
  have h : 0.107 ≤ s0 := by norm_num [s0,φ]
  have c : s0 ≤ 0.112 := by norm_num [s0,φ]
  unfold baseRate
  split
  · have p := (offRate z a).1
    have pos : 0 < cutAt a := by linarith only [p]
    have bd : r*s0 - bRate z a ≤ 0.4*D := by
      rw [bRate,sub_le_comm,le_div_iff₀ pos]
      have g : r*cutAt a ≤ 0.156+z+D := by
        linarith only [mul_le_mul_of_nonneg_left hb hr,he,hm,hi]
      linarith only [mul_le_mul_of_nonneg_right c (mul_nonneg hr pos.le),g,
        mul_le_mul_of_nonneg_left p hd,hd]
    linarith only [mul_le_mul_of_nonneg_right bd hv,mul_le_mul_of_nonneg_left
      (show v ≤ 0.156 by linarith only [he,hv']) hd,mul_le_mul_of_nonneg_right h hv,hd]
  linarith only [mul_le_of_le_one_left (mul_nonneg (by linarith : 0 ≤ s0) hv) hr',hd]

theorem discount_payment {b m e z D v u Y : ℝ} {a : Prop}
    (he : 0 ≤ e) (he' : e ≤ 0.312) (hz : 0 ≤ z) (hd : 0 ≤ D)
    (hb : cutAt a ≤ b) (hb' : b ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ b)
    (hi : m ≤ e/2+z+D) (ha : 0.335 < b → a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : 2*v ≤ e) (hx : v+u/2 ≤ maxX .mixed)
    (p : Payoff true 0.516 b (v+u/2) Y) :
    ω .mixed b - (b-m) - (costs true b u v e-s0*v+baseRate z a*v) -
      (targetFee e z a + 0.125*D) ≤ 3/4*cr .mixed*(m*Y) := by
  have bp : 0 < b := by linarith only [hb,(offRate z a).1]
  let r := m/b
  have hr : 0 ≤ r := div_nonneg hm bp.le
  have hr' : r ≤ 1 := (div_le_one bp).mpr hm'
  have eq : r*b = m := div_mul_cancel₀ _ bp.ne'
  have bill := mul_le_mul_of_nonneg_left (discount_child bp hb' hu hv hv' hx p) hr
  have rem := mul_le_of_le_one_left (sub_nonneg.mpr (cost_rest (v:=v) (E:=e) hb' hu)) hr'
  have child : ω .mixed b ≤ b := Stage.price_le .combined _
  have tw := mul_le_mul_of_nonneg_left child (sub_nonneg.mpr hr')
  have dd := disc_bound he hz hd bp.le hr hr' eq hi ha
  have ii := incoming_bound he' hz hd hb hr hr' eq hi hv hv'
  linarith only [bill,rem,tw,dd,ii,eq,congrArg (fun w => 3/4*cr .mixed*(w*Y)) eq,hd]

end Reservations.Exterior.Controls.Region
#print axioms Reservations.Exterior.Controls.Region.discount_payment
