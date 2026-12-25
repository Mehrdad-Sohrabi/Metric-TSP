import Reservations.ProposalTodayAssignedModel
import Reservations.ProposalTodayBase

/-! # Prices at the multiplier break as the smaller argument declines -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
open Real
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

def Budget (p e m u W : ℝ) := Good (m-e/2) p W (u-e) m (1-u-e/2)

variable {l e q c η f A B u v m g M x y z p w r : ℝ}

theorem bound_third (hg : g ≤ 0.25) (hM : 0.5 ≤ M) (hu : M ≤ 1) :
    3*h g ≤ 2*h M := by
  have h1 := h_mono (hg.trans (show (0.25:ℝ) ≤ 1 by norm_num))
    (show (0.25:ℝ) ≤ 1 by norm_num) hg
  have h2 := h_mono (hM.trans hu) hu hM
  have h3 : 3*h 0.25 ≤ 2*h 0.5 := by
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-0.25)) (exp_pos (-0.25)).le
    rw [←exp_add,show (-0.25:ℝ)+ -0.25 = -0.5 by norm_num] at he
    unfold h
    linarith only [he]
  linarith only [h1,h2,h3]

theorem shrink_pair (hm : 0 ≤ m) (hg : m ≤ g) (hM : g ≤ M)
    (ht : M ≤ 1) (hn : 0 ≤ z) (hz : g-m ≤ g*z)
    (hy : (1-m)*h g ≤ y*(h g+h M)) :
    (1-y*z)*(h g+h M) ≤ h m+h M := by
  have h1 := shift_h hm hg (hM.trans ht) hz
  linarith only [h1,mul_le_mul_of_nonneg_left hy hn]

theorem ordinary_drop (hm : 0 ≤ m) (hg : m ≤ g) (hM : g ≤ M)
    (ht : M ≤ 1) (hy : 1-m ≤ 2*y) : (1-m)*h g ≤ y*(h g+h M) := by
  have m1 := hg.trans (hM.trans ht)
  have h1 := h_mono (hM.trans ht) ht hM
  linarith only [mul_le_mul_of_nonneg_right hy (h_nn (hm.trans hg)),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ y by linarith)]

theorem moderate_drop (hm : 0.15 ≤ m) (hg : m ≤ g) (h₀ : g ≤ 0.25)
    (hM : 0.5 ≤ M) (ht : M ≤ 1) :
    (1-m)*h g ≤ 0.34*(h g+h M) := by
  linarith only [bound_third h₀ hM ht,
    mul_le_mul_of_nonneg_right hm (h_nn (show 0 ≤ g by linarith))]

theorem shrink (H : Good 1 (p*η) (lower e r g u) B g (1-u-e/2))
    (hp : 0 < p) (he : 0 ≤ e) (hm : e/2 < m) (hg : m ≤ g)
    (hM : g ≤ 1-u-e/2) (hB : B*(g-e/2) ≤ u-e)
    (hx : g-e/2 ≤ x*(lower e r g u))
    (hy : (1-m)*h g ≤ y*(h g+h (1-u-e/2)))
    (hxy : x ≤ 0.75 ∧ y ≤ 0.5)
    (price : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → (1-z)*η ≤ (1-x*z)*(1-y*z)) :
    Budget p e m u (lower e r m u) := by
  have hd : 0 < g-e/2 := by linarith
  let z := (g-m)/(g-e/2)
  have zn : 0 ≤ z := div_nonneg (sub_nonneg.mpr hg) hd.le
  have zu : z < 1 := (div_lt_one hd).mpr (by linarith)
  have zz : z*(g-e/2) = g-m := div_mul_cancel₀ _ hd.ne'
  have zl : g-m ≤ g*z := by linarith only [zz,mul_nonneg he zn]
  have h0 : 0 ≤ m := by linarith
  have h1 : 0 < 1-x*z := by linarith only [zu,mul_le_mul_of_nonneg_right hxy.1 zn]
  have h2 : 0 < 1-y*z := by linarith only [zu,mul_le_mul_of_nonneg_right hxy.2 zn]
  have hm' : (1-x*z)*lower e r g u ≤ lower e r m u := by
    unfold lower at hx ⊢
    linarith only [zz,mul_le_mul_of_nonneg_left hx zn]
  have hz := shrink_pair h0 hg hM H.M1 zn zl hy
  have hg0 := h0.trans hg
  have ha := add_nonneg (h_nn hg0) (h_nn (hg0.trans hM))
  have hw0 := mul_pos h1 H.w0
  have lift := H.lift hd hB
  have H₀ := mul_pos (mul_pos hp H.w0) lift.b0
  let L := 1-u-e/2
  refine ⟨hp,hw0.trans_le hm',lift.b0,hg.trans H.m1,H.M1,?_⟩
  calc
    m-e/2 = (1-z)*(g-e/2) := by linarith only [zz]
    _ ≤ (1-z)*(p*η*lower e r g u*(u-e)*(h g+h L)) :=
      mul_le_mul_of_nonneg_left lift.bound (sub_nonneg.mpr zu.le)
    _ = (1-z)*η*(p*lower e r g u*(u-e)*(h g+h L)) := by ring
    _ ≤ (1-x*z)*(1-y*z)*(p*lower e r g u*(u-e)*(h g+h L)) :=
      mul_le_mul_of_nonneg_right (price z zn zu.le) (mul_nonneg H₀.le ha)
    _ = p*((1-x*z)*lower e r g u)*(u-e)*((1-y*z)*(h g+h L)) := by ring
    _ ≤ p*lower e r m u*(u-e)*(h m+h L) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hp.le) lift.b0.le)
        hz (mul_nonneg h2.le ha) (mul_pos (mul_pos hp (hw0.trans_le hm')) lift.b0).le

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.shrink
