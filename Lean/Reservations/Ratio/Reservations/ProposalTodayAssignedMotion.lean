import Reservations.ProposalTodayAssignedModel

/-! # Increasing width past the assignment break

Along the width direction one affine multiplier increases and the
singleton loss is limited. Their product pays for replacing the
decreasing margin by its value at the lower width, with a factor
0.97 in the small rows and exactly one in the large rows.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
open Real
set_option maxHeartbeats 5300000
set_option maxRecDepth 15000
variable {l e q c η f A B u v m z p w a b r : ℝ}

theorem half_increment (hn : 0 ≤ e) (he : e ≤ 0.24) (hm : 0 ≤ m)
    (hv : e < v) (hu : v ≤ u) (hi : u ≤ 1/2) :
    (v-e+(u-v)/2)*(h m+h (1-v-e/2)) ≤ (u-e)*(h m+h (1-u-e/2)) := by
  rw [mul_add,mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_right (by linarith) (h_nn hm))
  have side : (u-e)*(u+e/2) ≤ (1-v-e/2)/2 := by
    linarith only [mul_le_mul_of_nonneg_right hi
      (show 0 ≤ u-e/2+1 by linarith),sq_nonneg e,hu]
  have key : (v-e+(u-v)/2)*(1-v-e/2) ≤ (u-e)*(1-u-e/2)*(u-v+1) := by
    linarith only [mul_le_mul_of_nonneg_left side (sub_nonneg.mpr hu)]
  unfold h
  rw [← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right key (exp_pos _).le).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (by linarith))
  exact (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

def slopes (c a b : ℝ) :=
  (c = 0.97 ∧ a = 1/2 ∧ b = 0.99) ∨ (c = 1 ∧ a = 0.63 ∧ b = 1.37)

theorem slopes.nonneg (s : slopes c a b) : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ c ≤ 1 := by
  rcases s with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num

theorem slopes.mix (s : slopes c a b) (_hn : 0 ≤ z) :
    c*(1+3*z) ≤ (1+(a+b)*z)*(1+z) := by
  rcases s with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · linarith only [sq_nonneg (149*z-21)]
  linarith only [sq_nonneg z]

theorem slopes.pay (s : slopes c a b) (hn : 0 ≤ z) (hp : 0 < p)
    (lo : p*(1+z) ≤ w) (shift : r ≤ w+2*z*p) :
    c*r ≤ (1+a*z)*(1+b*z)*w := by
  obtain ⟨ha,hb,hc,ht⟩ := s.nonneg
  have wn := (mul_pos hp (show 0 < 1+z by linarith)).le.trans lo
  have hw : 0 ≤ 1+(a+b)*z-c := by linarith only [ht,mul_nonneg (add_nonneg ha hb) hn]
  have hm := mul_le_mul_of_nonneg_right (s.mix hn) hp.le
  have ht' := mul_le_mul_of_nonneg_left lo hw
  have hb' := mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg z)) wn
  linarith only [hm,ht',hb',mul_le_mul_of_nonneg_left shift hc]

variable (D : Model l e q c η f A B)
include D

theorem Model.slopes_exist (hv : cut l ≤ v) (ht : v ≤ 1/2) :
    ∃ a b, slopes c a b ∧ a*(v-e) ≤ (v-0.12*e)/2 ∧
      b*(2*v-2.5*l) ≤ 2*(v-0.12*e) := by
  have h1 := D.lo
  have h2 := D.step
  have h3 := D.start
  have h4 := D.hi
  unfold cut at hv
  rcases D.small with hc|⟨hc,hl⟩
  · exact ⟨1/2,0.99,.inl ⟨hc,rfl,rfl⟩,by linarith,by linarith⟩
  exact ⟨0.63,1.37,.inr ⟨hc,rfl,rfl⟩,by linarith,by linarith⟩

theorem Model.increase_mult (hv : cut l ≤ v) (hu : v ≤ u) (hz : 0 ≤ z)
    (eq : z*(v-0.12*e) = u-v) (hb : b*(2*v-2.5*l) ≤ 2*(v-0.12*e)) :
    (1+b*z)*mult l v ≤ mult l u := by
  rw [D.mult_after hv, D.mult_after (hv.trans hu), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [eq,mul_le_mul_of_nonneg_left hb hz])
    D.pt.le

theorem Model.increase_pair (hm : 0 ≤ m) (hv : cut l ≤ v) (hu : v ≤ u)
    (hi : u ≤ 1/2) (hz : 0 ≤ z) (eq : z*(v-0.12*e) = u-v)
    (ha : a*(v-e) ≤ (v-0.12*e)/2) :
    (1+a*z)*((v-e)*(h m+h (1-v-e/2))) ≤ (u-e)*(h m+h (1-u-e/2)) := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (show (1+a*z)*(v-e) ≤ v-e+(u-v)/2 by
      linarith only [eq,mul_le_mul_of_nonneg_left ha hz])
    (add_nonneg (h_nn hm) (h_nn (by linarith only [D.hi,hu,hi])))).trans
      (half_increment D.nn D.hi hm (D.top.1.trans_le hv) hu hi)

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.Model.increase_pair
