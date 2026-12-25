import Reservations.ProposalTodayCap
import Reservations.ProposalTodayRatio

/-!
# Capped head prices on the I side

The first margin alone suffices up to width 0.28. At that width,
each of the first margin and the sum of the two singleton terms
decreases by at most half the normalized drop in m.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
set_option maxHeartbeats 5000000
set_option maxRecDepth 11000
variable {e q m u r g T : ℝ}

theorem cap_drop (A : face e q g 0.28 (left e r g 0.28))
    (hn : 0 ≤ e) (hm : e/2 < m) (hg : m ≤ g)
    (ht : g ≤ 1-0.28-e/2) (hw : 2*(g-e/2) ≤ left e r g 0.28) :
    face e q m 0.28 (left e r m 0.28) := by
  unfold face at A ⊢
  let z := (g-m)/(g-e/2)
  have hd : 0 < g-e/2 := by linarith
  have zn : 0 ≤ z := div_nonneg (sub_nonneg.mpr hg) hd.le
  have zu : z < 1 := (div_lt_one hd).mpr (by linarith)
  have zz : z*(g-e/2) = g-m := div_mul_cancel₀ _ hd.ne'
  have zl : g-m ≤ g*z := by linarith only [zz,mul_nonneg hn zn]
  have h0 : 0 ≤ m := by linarith
  have h1 : 0 < 1-z/2 := by linarith
  have hw' : (1-z/2)*left e r g 0.28 ≤ left e r m 0.28 := by
    unfold left at hw ⊢
    linarith only [zz,mul_le_mul_of_nonneg_left hw zn]
  have h3 := shift_pair h0 hg ht le_rfl A.M1 zn zl
  let M := 1-0.28-e/2
  have hp := add_nonneg (h_nn (h0.trans hg)) (h_nn (h0.trans (hg.trans ht)))
  have hv := mul_le_mul_of_nonneg_right
    (show 1-z/2 ≤ 1-z*(1-m)/2 by linarith only [mul_nonneg zn h0]) hp
  have hw0 := mul_pos h1 A.w0
  refine ⟨A.p0,hw0.trans_le hw',A.b0,hg.trans A.m1,A.M1,?_⟩
  calc
    m-e/2 = (1-z)*(g-e/2) := by linarith only [zz]
    _ ≤ (1-z/2)*(1-z/2)*(g-e/2) :=
      mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg z]) hd.le
    _ ≤ (1-z/2)*(1-z/2)*(q*retention*(1-e)*left e r g 0.28*(0.28-e)*(h g+h M)) :=
      mul_le_mul_of_nonneg_left A.bound (mul_pos h1 h1).le
    _ = q*retention*(1-e)*((1-z/2)*left e r g 0.28)*(0.28-e)*
      ((1-z/2)*(h g+h M)) := by ring
    _ ≤ q*retention*(1-e)*left e r m 0.28*(0.28-e)*(h m+h M) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' A.p0.le) A.b0.le)
        (hv.trans h3) (mul_nonneg h1.le hp)
        (mul_pos (mul_pos A.p0 (hw0.trans_le hw')) A.b0).le

theorem Cap.capped (A : Cap e q) (hn : 0 ≤ e) (he : e ≤ 0.14)
    (hm : e/2 < m) (hi : m ≤ 0.28-e/2) :
    face e q m 0.28 (left e (weight m) m 0.28) := by
  rcases lt_or_ge m 0.15 with h1|h1
  · rw [weight,ite_eq_left h1]
    apply cap_drop _ hn hm h1.le (by linarith) (by unfold left;linarith)
    unfold face left retention
    apply Good.lift (b:=1.75) _ (by linarith) (by linarith)
    convert A.short using 1 <;> ring
  have hw : 1/4 ≤ weight m := by
    rw [weight,ite_eq_right h1.not_gt]; split <;> norm_num
  have lower : left e (1/4) m 0.28 ≤ left e (weight m) m 0.28 := by
    unfold left; linarith only [mul_le_mul_of_nonneg_right hw hn]
  apply Good.increase _ (sub_pos.mpr hm) lower
  apply cap_drop _ hn hm hi (by linarith) (by unfold left;linarith)
  unfold face left retention
  apply Good.lift (b:=1) _ (by linarith) (by linarith)
  convert A.tip using 1 <;> ring

theorem Cap.at_zero (A : Cap e q) (hm : e/2 < m) (hn : 0 ≤ e)
    (hi : m ≤ 0.28-e/2) :
    face e q m (m+e/2) (left e (weight m) m (m+e/2)) := by
  unfold face
  apply Good.lift (b:=1) _ (by linarith) (by linarith)
  dsimp only [retention,left]
  rcases lt_or_ge m 0.15 with h1|h1
  · rw [weight,ite_eq_left h1]
    obtain ⟨t,ht,hu,rfl⟩ := weights hm.le h1.le
    convert A.b1.mix A.b2 zero_lt_one ht hu using 1 <;> ring
  have hw : 1/4 ≤ weight m := by
    rw [weight,ite_eq_right h1.not_gt]; split <;> norm_num
  apply Good.increase _ zero_lt_one
    (show 1-2*(m+e/2)+m-1.5*e+2.5*(1/4)*e ≤ 1-2*(m+e/2)+m-1.5*e+2.5*weight m*e
      by linarith only [mul_le_mul_of_nonneg_right hw hn])
  obtain ⟨t,ht,hu,rfl⟩ := weights h1 hi
  convert A.b3.mix A.tip zero_lt_one ht hu using 1 <;> ring

theorem Cap.width (A : Cap e q) (hn : 0 ≤ e) (he : e ≤ 0.14)
    (hm : e/2 < m) (hu : m+e/2 ≤ u) (hi : u ≤ 0.28) :
    face e q m u (max (left e (weight m) m u) (right e (weight m) u)) := by
  have h : m ≤ 0.28-e/2 := by linarith
  have L := A.at_zero hm hn h
  have R := A.capped hn he hm h
  apply Good.increase _ (sub_pos.mpr hm) (le_max_left _ _)
  unfold face at L R
  unfold left at L R ⊢
  generalize weight m = w at *
  obtain ⟨t,ht,ht',rfl⟩ := weights hu hi
  convert L.mix R (sub_pos.mpr hm) ht ht' using 1 <;> ring
theorem Cap.sideI (A : Cap e q) (hn : 0 ≤ e) (he : e ≤ 0.14)
    (hu : e < u) (hi : u ≤ 0.28) (ht : 0 ≤ T) (hl : T < u-e) :
    1 ≤ q * factorI e u T := by
  let m := u-T-e/2
  have hm : e/2 < m := by unfold m; linarith
  have G := A.width hn he hm (show m+e/2 ≤ u by unfold m; linarith) hi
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
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Cap.sideI
