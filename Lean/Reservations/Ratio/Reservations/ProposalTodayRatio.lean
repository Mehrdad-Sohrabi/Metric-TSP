import Reservations.ProposalTodayConvex

/-!
# Reducing a crossing segment to its tip

If the smaller singleton argument drops from g to m then the width and
the second margin on the crossing line both drop by (g-m)/3. Normalize
the drop in m by g-e/2 to preserve the exact reserve denominator.
-/
noncomputable section

namespace Reservations.Exterior.Proposals.Small.Survivor
open Real
set_option maxHeartbeats 2500000

variable {z m g M L e r : ℝ}

/-- A lower bound for a shifted singleton using exp(x) ≥ 1+x. -/
theorem shift_h (hm : 0 ≤ m) (hg : m ≤ g) (hg' : g ≤ 1)
    (hz : g-m ≤ g*z) :
    (1-(1-m)*z) * h g ≤ h m := by
  have cmp : (1-(1-m)*z)*g ≤ m*(g-m+1) := by
    linarith only [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr (hg.trans hg'))]
  unfold h
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right cmp (exp_pos _).le).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  exact (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq
    (by rw [← exp_add,show g-m + -g = -m by ring])

/-- The larger singleton starts above the smaller one and increases. -/
theorem shift_pair (hm : 0 ≤ m) (hg : m ≤ g) (hM : g ≤ M)
    (hl : M ≤ L) (ht : L ≤ 1) (hn : 0 ≤ z) (hz : g-m ≤ g*z) :
    (1-z*(1-m)/2)*(h g + h M) ≤ h m + h L := by
  have mg := h_mono (hM.trans (hl.trans ht)) (hl.trans ht) hM
  have ml := h_mono (hl.trans ht) ht hl
  have scale := mul_le_mul_of_nonneg_left mg (mul_nonneg hn
    (sub_nonneg.mpr (hg.trans (hM.trans (hl.trans ht)))))
  linarith only [scale,ml,shift_h hm hg (hM.trans (hl.trans ht)) hz]

private theorem cubic_low (hm : 0 ≤ m) (hz : 0 ≤ z) (hu : z ≤ 1) :
    1-z ≤ (1-z/4)*(1-z/4)*(1-z*(1-m)/2) := by
  have hz' : 0 ≤ 1-z/4 := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show 1-z/2 ≤ 1-z*(1-m)/2 by linarith only [mul_nonneg hz hm]) (mul_nonneg hz' hz'))
  linarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 10-z by linarith)]

private theorem cubic_high (hm : 1/4 ≤ m) (hg : 0.395 ≤ g) (hn : 0 ≤ z) (hu : z ≤ 1)
    (hz : g-m ≤ g*z) :
    1-z ≤ (1-z/3)*(1-z/3)*(1-z*(1-m)/2) := by
  have hq : 0 ≤ 1-z/3 := by linarith
  rcases le_or_gt (1/3) m with hi|hi
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (show 1-z/3 ≤ 1-z*(1-m)/2 by
        linarith only [mul_le_mul_of_nonneg_left hi hn]) (mul_nonneg hq hq))
    linarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 9-z by linarith)]
  have lo : 0.15 ≤ z := by
    by_contra! bad
    linarith only [mul_le_mul_of_nonneg_left bad.le
      (show 0 ≤ g by linarith only [hg]),hi,hz,hg]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show 1-3*z/8 ≤ 1-z*(1-m)/2 by
      linarith only [mul_le_mul_of_nonneg_left hm hn]) (mul_nonneg hq hq))
  linarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hu),
    mul_nonneg hn (show 0 ≤ 23*z-3 by linarith only [lo])]

theorem compensate (hm : 0 ≤ m) (hn : 0 ≤ z) (hu : z ≤ 1)
    (hz : g-m ≤ g*z)
    (hr : r = 1/4 ∨ r = 1/3 ∧ 1/4 ≤ m ∧ 0.395 ≤ g) :
    1-z ≤ (1-r*z)*(1-r*z)*(1-z*(1-m)/2) := by
  rcases hr with rfl|⟨rfl,h,g⟩
  · convert cubic_low hm hn hu using 1; ring
  convert cubic_high h g hn hu hz using 1; ring

def Compensation (r m g e : ℝ) := r = 1/4 ∨
  r = 1/3 ∧ ((1/4 ≤ m ∧ 0.395 ≤ g) ∨ 3*(1-m)*(g-e/2) ≤ 2*g)

theorem meeting_factor (hm : 0 ≤ m) (hg : m ≤ g) (hM : g ≤ M)
    (hl : M ≤ L) (ht : L ≤ 1) (hn : 0 ≤ z) (hu : z ≤ 1)
    (he : 0 ≤ e) (h0 : 0 < g) (hz : z*(g-e/2) = g-m)
    (hr : Compensation r m g e) :
    ∃ c : ℝ, 0 ≤ c ∧ c*(h g + h M) ≤ h m + h L ∧ 1-z ≤ (1-r*z)*(1-r*z)*c := by
  have zl : g-m ≤ g*z := by linarith only [hz,mul_nonneg he hn]
  by_cases old : r = 1/4 ∨ r = 1/3 ∧ 1/4 ≤ m ∧ 0.395 ≤ g
  · exact ⟨1-z*(1-m)/2,by linarith only [hu,mul_nonneg hn hm],
      shift_pair hm hg hM hl ht hn zl,compensate hm hn hu zl old⟩
  obtain ⟨rfl,hc⟩ := hr.resolve_left (mt Or.inl old)
  have scale := hc.resolve_left (fun hp => old (.inr ⟨rfl,hp⟩))
  let a := (g-m)/g
  have a0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hg) h0.le
  have az : g*a = g-m := mul_div_cancel₀ _ h0.ne'
  have ha : a*(1-m)/2 ≤ z/3 := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [mul_le_mul_of_nonneg_left scale hn,
      congrArg (fun x => x*(1-m)) (hz.trans az.symm)]
  refine ⟨1-z/3,by linarith,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1)
      (add_nonneg (h_nn h0.le) (h_nn (h0.le.trans hM)))).trans
        (shift_pair hm hg hM hl ht a0 az.symm.le)
  linarith only [mul_nonneg (sq_nonneg z) (show 0 ≤ 9-z by linarith)]
end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.compensate
