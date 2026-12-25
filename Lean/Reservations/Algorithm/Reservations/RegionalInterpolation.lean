import Reservations.RegionalCorners

/-!
# Extending the regional comparison to every X

Use the larger of the chosen slope and the first slope. This gives a
concave quadratic on each piece, with its value no larger than the
one for the chosen slope. The high-share formula is affine.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
set_option maxHeartbeats 1500000
open Score

def blend (t a b : ℝ) := (1-t)*a+t*b

theorem blend_mono {t a b c d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : a ≤ c) (hb : b ≤ d) : blend t a b ≤ blend t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left hb ht)

theorem blend_sub {t a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (lo : a ≤ b) :
    a ≤ blend t a b ∧ blend t a b ≤ b := by
  unfold blend
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left lo ht],
    by linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr ht')]⟩

theorem blend_above {a b : ℝ} (ha : a ≤ b) {x : ℝ} (hx : a ≤ x) (hx' : x ≤ b) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x = blend s a b := by
  rcases ha.eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by unfold blend; linarith⟩
  let s := (x-a)/(b-a)
  have p := sub_pos.mpr h
  have e : s*(b-a) = x-a := div_mul_cancel₀ _ p.ne'
  exact ⟨s,div_nonneg (sub_nonneg.mpr hx) p.le,(div_le_one p).mpr (by linarith),
    by unfold blend; linarith only [e]⟩

theorem slope_interp (S : ℕ → ℝ) (j : ℕ)
    (hd : Score.slope S 1 ≤ Score.slope S j)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (u a b : ℝ) :
    blend t (Score.estimate S (u+a) j) (Score.estimate S (u+b) j) ≤
    Score.estimate S (u+blend t a b) j := by
  have p := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
    (mul_nonneg (sq_nonneg (a-b)) (sub_nonneg.mpr hd))
  unfold blend Score.estimate Trials.line
  linarith only [p]

theorem slope_one (S : ℕ → ℝ) (j : ℕ) (hd : Score.slope S j ≤ Score.slope S 1)
    {m : ℝ} (hm : 0 ≤ m) : Score.estimate S m 1 ≤ Score.estimate S m j := by
  have h : 0 ≤ 1-Trials.line m := by unfold Trials.line; linarith only [hm]
  unfold Score.estimate
  linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hm h)]

theorem cr_pos (m : Mode) : 0 ≤ cr m := by cases m <;> norm_num [cr]

theorem bound_interp (m : Mode) {z : ℝ} (hz : 0 < z)
    (j : ℕ) (hd : Score.slope (points m z) 1 ≤ Score.slope (points m z) j)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (a b : ℝ) :
    blend t (bound m j z a) (bound m j z b) ≤ bound m j z (blend t a b) := by
  unfold bound
  split
  · have h := slope_interp _ _ hd ht ht' (1-z) a b
    unfold blend at *
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (cr_pos m) hz.le)]
  · unfold Score.highBound blend
    exact le_of_eq (by ring)

theorem bound_one (m : Mode) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (j : ℕ) (hd : Score.slope (points m z) j ≤ Score.slope (points m z) 1)
    {x : ℝ} (hx : 0 ≤ x) : bound m 1 z x ≤ bound m j z x := by
  unfold bound
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (cr_pos m) hz.le)
  split
  · exact slope_one _ _ hd (by linarith only [hz',hx])
  · exact le_rfl

def Aligned (m : Mode) (a b : ℝ) :=
  m = .mixed → (b ≤ pivot ∨ pivot ≤ a) ∧ (b ≤ 0.165 ∨ 0.165 ≤ a)

theorem max_line {t a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ab : a ≤ b)
    (k d : ℝ) (hk : 0 ≤ k) (h : k*b ≤ d ∨ d ≤ k*a) :
    max 0 (k*blend t a b-d) = blend t (max 0 (k*a-d)) (max 0 (k*b-d)) := by
  have ⟨ha,hb⟩ := blend_sub ht ht' ab
  rcases h with h|h
  · rw [max_eq_left (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hb hk).trans h)),
      max_eq_left (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left ab hk).trans h)),
      max_eq_left (sub_nonpos.mpr h)]
    simp [blend]
  · rw [max_eq_right (sub_nonneg.mpr (h.trans (mul_le_mul_of_nonneg_left ha hk))),
      max_eq_right (sub_nonneg.mpr h),
      max_eq_right (sub_nonneg.mpr (h.trans (mul_le_mul_of_nonneg_left ab hk)))]
    unfold blend
    ring

theorem price_affine {m : Mode} {t a b : ℝ} (z : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ab : a ≤ b) (h : Aligned m a b) :
    price m z (blend t a b) = blend t (price m z a) (price m z b) := by
  by_cases e : m = .mixed
  · obtain ⟨h1,h2⟩ := h e
    have p := max_line ht ht' ab 1 pivot zero_le_one (by simpa using h1)
    simp only [one_mul] at p
    have q := max_line ht ht' ab 2 0.33 (by norm_num)
      (by rcases h2 with h2|h2; exact .inl (by linarith); exact .inr (by linarith))
    unfold price
    rw [p,q]
    unfold blend
    ring
  · simp [price,chargeJ,chargeL,e,blend]
    ring

theorem addon_affine (t z a b : ℝ) :
    addOn z (blend t a b) = blend t (addOn z a) (addOn z b) := by
  unfold addOn blend
  split <;> ring

theorem demand_affine {m : Mode} {t a b : ℝ} (z : ℝ) (two : Bool)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ab : a ≤ b) (h : Aligned m a b) :
    demand m two z (blend t a b) = blend t (demand m two z a) (demand m two z b) := by
  unfold demand
  rw [price_affine z ht ht' ab h,addon_affine]
  split <;> unfold blend <;> ring

theorem between_corners {m : Mode} {i k : Expr} (ha : Corner m i) (hb : Corner m k)
    {z x : ℝ} (hz : 0 < z) (hz' : z ≤ 1) {two : Bool} (h : applies m two z)
    (h1 : i.val z ≤ x) (h2 : x ≤ k.val z) (a : Aligned m (i.val z) (k.val z))
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 8)
    (hd : Score.slope (points m z) 1 ≤ Score.slope (points m z) j) :
    demand m two z x ≤ bound m j z x := by
  have ab := h1.trans h2
  obtain ⟨s,hs,hs',rfl⟩ := blend_above ab h1 h2
  rw [demand_affine z two hs hs' ab a]
  exact (blend_mono hs hs' (at_corner ha hj hj' hz hz' h)
    (at_corner hb hj hj' hz hz' h)).trans (bound_interp m hz j hd hs hs' _ _)

theorem scalar_steep {m : Mode} {z x : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ maxX m) {two : Bool} (h : applies m two z)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 8)
    (hd : Score.slope (points m z) 1 ≤ Score.slope (points m z) j) :
    demand m two z x ≤ bound m j z x := by
  by_cases e : m = .mixed
  · subst m
    by_cases s : x ≤ 0.165
    · refine between_corners .left (.early rfl) hz hz' h (by simpa using hx)
        (by norm_num at s ⊢; exact s) ?_ hj hj' hd
      intro _
      exact ⟨.inl (by norm_num [pivot]),.inl (by norm_num)⟩
    by_cases r : x ≤ pivot
    · refine between_corners (.early rfl) (.middle rfl) hz hz' h
        (by norm_num at s ⊢; linarith) (by simpa using r) ?_ hj hj' hd
      intro _
      exact ⟨.inl (by simp),.inr (by norm_num)⟩
    · refine between_corners (.middle rfl) .right hz hz' h
        (by simp; exact le_of_not_ge r) (by simpa using hx') ?_ hj hj' hd
      intro _
      exact ⟨.inr (by simp),.inr (by norm_num [pivot])⟩
  exact between_corners .left .right hz hz' h (by simpa using hx) (by simpa using hx')
    (fun a => (e a).elim) hj hj' hd

/-- All four rows, all eight secants, every share 0 < z ≤ 1 and every
    X in the corresponding interval. -/
theorem scalar {m : Mode} {z x : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ maxX m) {two : Bool} (h : applies m two z)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 8) :
    demand m two z x ≤ bound m j z x := by
  rcases le_total (Score.slope (points m z) 1) (Score.slope (points m z) j) with a|a
  · exact scalar_steep hz hz' hx hx' h hj hj' a
  exact (scalar_steep hz hz' hx hx' h (j:=1) le_rfl (by decide) le_rfl).trans
    (bound_one m hz hz' j a hx)

end Reservations.Exterior.Controls.Region
