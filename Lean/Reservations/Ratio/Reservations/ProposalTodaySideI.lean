import Reservations.ProposalTodayRidge

/-!
# Side I for the full width interval

At fixed m the first margin decreases with u until it crosses the
second. The left piece follows by interpolation. The right piece is
increasing, even after the decrease in the larger singleton argument.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
set_option maxHeartbeats 4300000
set_option maxRecDepth 12000
variable {e q m M a r u T d : ℝ}

theorem right_gain (hn : 0 ≤ e) (_he : e ≤ 0.24) (hm : 0 ≤ m)
    (ha : e < a) (hu : a ≤ u) (hi : u ≤ 1/2) :
    (a-e)*(h m+h (1-a-e/2)) ≤ (u-e)*(h m+h (1-u-e/2)) := by
  rw [mul_add,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right hu _) (h_nn hm)) ?_
  unfold h
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    (mul_nonneg (by linarith) (by linarith))
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1-a-u+e/2 by linarith)]

theorem right_move (A : face e q m a (right e r a)) (hn : 0 ≤ e)
    (he : e ≤ 0.24) (hm : e/2 < m) (hu : a ≤ u) (hi : u ≤ 1/2) :
    face e q m u (right e r u) := by
  unfold face at A ⊢
  have ha := sub_pos.mp A.b0
  have inc : right e r a ≤ right e r u := by unfold right; linarith
  have h0 : 0 ≤ m := by linarith
  have h1 := add_nonneg (h_nn h0) (h_nn (show 0 ≤ 1-a-e/2 by linarith))
  refine ⟨A.p0,A.w0.trans_le inc,by linarith,A.m1,by linarith,A.bound.trans ?_⟩
  rw [mul_assoc _ (a-e),mul_assoc _ (u-e)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left inc A.p0.le) (right_gain hn he h0 ha hu hi)
    (mul_nonneg A.b0.le h1) (mul_pos A.p0 (A.w0.trans_le inc)).le

theorem left_move (A : face e q m a (left e r m a)) (B : ridge e q r m)
    (hm : e/2 < m) (hu : a ≤ u) (hi : u ≤ meet e r m) :
    face e q m u (left e r m u) := by
  unfold ridge at B
  rw [← meet_eq] at B
  unfold face left at A B ⊢
  obtain ⟨t,ht,ht',rfl⟩ := weights hu hi
  convert A.mix B (sub_pos.mpr hm) ht ht' using 1 <;> ring

theorem Bounds.width (A : Bounds e q d) (hd₀ : Slope e d) (hn : 0 ≤ e) (he : e ≤ 0.24)
    (hm : e/2 < m) (hu : m+e/2 ≤ u) (hi : u ≤ 1/2) :
    face e q m u (max (left e (weight m) m u) (right e (weight m) u)) := by
  have B := A.at_zero hn he hm (by linarith)
  have hleft (v : ℝ) (h : v ≤ meet e (weight m) m) :
      right e (weight m) v ≤ left e (weight m) m v := by
    unfold right left
    unfold meet at h
    linarith only [h]
  have hright (v : ℝ) (h : meet e (weight m) m ≤ v) :
      left e (weight m) m v ≤ right e (weight m) v := by
    unfold right left
    unfold meet at h
    linarith only [h]
  rcases le_or_gt u (meet e (weight m) m) with hl|hl
  · rw [max_eq_left (hleft _ (hu.trans hl))] at B
    rw [max_eq_left (hleft _ hl)]
    exact left_move B (A.ridge_all hd₀ hn he hm (hu.trans hl)) hm hu hl
  rw [max_eq_right (hright _ hl.le)]
  rcases le_or_gt (m+e/2) (meet e (weight m) m) with hx|hx
  · exact right_move (A.ridge_all hd₀ hn he hm hx) hn he hm hl.le hi
  rw [max_eq_right (hright _ hx.le)] at B
  exact right_move B hn he hm hu hi

theorem Bounds.sideI (A : Bounds e q d) (hd₀ : Slope e d) (hn : 0 ≤ e) (he : e ≤ 0.24)
    (hu : e < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-e) :
    1 ≤ q * factorI e u T := by
  let m := u-T-e/2
  have hm : e/2 < m := by unfold m; linarith
  have G := A.width hd₀ hn he hm (show m+e/2 ≤ u by unfold m; linarith) hi
  unfold face at G
  have one : margin1 e e u T m = (1-e) * left e (weight m) m u := by
    unfold margin1 firstW baseW prob left
    dsimp only [m]
    ring
  have two : margin2 e u m = (1-e) * right e (weight m) u := by
    unfold margin2 secondW prob right
    ring
  have hd := sub_pos.mpr ((div_lt_one (sub_pos.mpr hu)).mpr hl)
  dsimp only [factorI,factor]
  rw [one,two,← mul_max_of_nonneg _ _ (show 0 ≤ 1-e by linarith),
    mul_div_assoc',le_div_iff₀ hd,one_mul]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hu)
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (sub_pos.mpr hu).ne']
  exact (show u-e-T = m-e/2 by unfold m;ring).le.trans
    (G.bound.trans_eq (by dsimp only [m]; ring))

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Bounds.sideI
