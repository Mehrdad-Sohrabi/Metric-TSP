import Reservations.ProposalTodayBounds

/-! # Side I at zero reserve and at the tips of the three crossing segments -/
noncomputable section

namespace Reservations.Exterior.Proposals.Small.Survivor
set_option maxHeartbeats 5500000
set_option maxRecDepth 13000

def left (e r m u : ℝ) := 1-2*u + m - 1.5*e + 2.5*r*e
def right (e r u : ℝ) := u + (r - 1/4)*e
def meet (e r m : ℝ) := (1+m-(1.25-1.5*r)*e)/3
def face (e q m u w : ℝ) :=
  Good (m-e/2) (q*retention*(1-e)) w (u-e) m (1-u-e/2)
def ridge (e q r m : ℝ) :=
  face e q m (meet e r m) (right e r (meet e r m))

variable {e q m p w b d k M r s : ℝ}

theorem Good.lift (H : Good 1 p w b m M) (hk : 0 < k) (hd : b*k ≤ d) :
    Good k p w d m M := by
  have hh : 0 < h m + h M := by
    by_contra! contra
    exact (zero_lt_one.trans_le H.bound).not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (mul_pos H.p0 H.w0) H.b0).le contra)
  refine ⟨H.p0,H.w0,(mul_pos H.b0 hk).trans_le hd,H.m1,H.M1,?_⟩
  have h1 := mul_le_mul_of_nonneg_right H.bound hk.le
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (mul_pos H.p0 H.w0).le) hh.le
  linarith only [h1,h2]

theorem meet_eq (e r m : ℝ) :
    left e r m (meet e r m) = right e r (meet e r m) := by
  unfold meet left right
  ring

theorem Bounds.at_zero (A : Bounds e q s) (_hn : 0 ≤ e) (_he : e ≤ 0.24)
    (hm : e/2 < m) (hi : m ≤ 0.5-e/2) :
    face e q m (m+e/2)
      (max (left e (weight m) m (m+e/2)) (right e (weight m) (m+e/2))) := by
  unfold face
  apply Good.lift (b:=1) _ (by linarith) (by linarith)
  dsimp only [retention,left,right]
  rcases lt_or_ge m 0.15 with h1|h1
  · rw [weight,ite_eq_left h1]
    apply Good.increase _ zero_lt_one (le_max_left _ _)
    obtain ⟨t,ht,hu,rfl⟩ := weights hm.le h1.le
    convert A.b1.mix A.b2 zero_lt_one ht hu using 1 <;> ring
  rcases lt_or_ge m 0.25 with h2|h2
  · rw [weight,ite_eq_right h1.not_gt,ite_eq_left h2]
    apply Good.increase _ zero_lt_one (le_max_left _ _)
    obtain ⟨t,ht,hu,rfl⟩ := weights h1 h2.le
    convert A.b3.mix A.b4 zero_lt_one ht hu using 1 <;> ring
  rw [weight,ite_eq_right h1.not_gt,ite_eq_right h2.not_gt]
  rcases le_or_gt m (0.5-1.125*e) with h3|h3
  · apply Good.increase _ zero_lt_one (le_max_left _ _)
    obtain ⟨t,ht,hu,rfl⟩ := weights h2 h3
    convert A.b5.mix A.b6 zero_lt_one ht hu using 1 <;> ring
  apply Good.increase _ zero_lt_one (le_max_right _ _)
  obtain ⟨t,ht,hu,rfl⟩ := weights h3.le hi
  convert A.b6.mix A.b7 zero_lt_one ht hu using 1 <;> ring

theorem Bounds.first_tip (A : Bounds e q s) (hn : 0 ≤ e) (he : e ≤ 0.24) :
    ridge e q 0 0.15 := by
  unfold ridge face meet right
  exact A.c1.lift (by linarith) (by
    linarith only [mul_nonneg hn (sub_nonneg.mpr he)])

theorem Bounds.second_tip (A : Bounds e q s) (hs : Slope e s) (hn : 0 ≤ e) (he : e ≤ 0.24) :
    ridge e q (1/4) 0.25 := by
  unfold ridge face meet right
  refine A.c2.lift (by linarith) ?_
  rcases hs with ⟨rfl,hu⟩|rfl
  · linarith only [hn,mul_nonneg hn (sub_nonneg.mpr hu)]
  linarith only [hn,mul_nonneg hn (sub_nonneg.mpr he)]

theorem Bounds.middle_tip (A : Bounds e q s) (hn : 4/19 ≤ e) (he : e ≤ 0.24) :
    ridge e q (1/4) (0.5-1.1875*e) := by
  unfold ridge face
  apply Good.lift (b:=1) _ (by linarith) (by unfold meet; linarith)
  unfold meet right retention
  have hl : 0.15 ≤ 0.5-1.1875*e := by linarith
  have hu : 0.5-1.1875*e ≤ 0.25 := by linarith
  obtain ⟨t,ht,ht',hm⟩ := weights hl hu
  rw [hm]
  have eq : e = (0.5 - ((1-t)*0.15+t*0.25))/1.1875 := (eq_div_iff (by norm_num)).mpr (by linarith)
  have hb := A.b3.mix A.b4 zero_lt_one ht ht'
  rw [eq] at hb ⊢
  convert hb using 1 <;> ring

theorem Bounds.third_tip (A : Bounds e q s) (he : e ≤ 0.24) :
    ridge e q (1/3) (0.5-1.125*e) := by
  unfold ridge face
  apply Good.lift (b:=1) _ (by linarith) (by unfold meet; linarith)
  unfold meet right retention
  convert A.b6 using 1 <;> ring

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Bounds.at_zero
