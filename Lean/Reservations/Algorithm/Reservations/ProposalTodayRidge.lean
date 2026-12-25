import Reservations.ProposalTodayBase
import Reservations.ProposalTodayRatio
/-! # Paying all crossings, including the two jumps of the weight -/
noncomputable section

namespace Reservations.Exterior.Proposals.Small.Survivor
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {e q m g p W B M L r t w b : ℝ}

theorem Good.slide (A : Good (g-e/2) p W B g M)
    (he : 0 ≤ e) (hm : e/2 < m) (hg : m ≤ g)
    (hM : g ≤ M) (hl : M ≤ L) (ht : L ≤ 1)
    (hw : 3*w = 3*W - (g-m)) (hb : 3*b = 3*B - (g-m))
    (hw' : g-e/2 ≤ 3*r*W) (hb' : g-e/2 ≤ 3*r*B)
    (hr : Compensation r m g e) :
    Good (m-e/2) p w b m L := by
  have hd : 0 < g-e/2 := by linarith
  let z := (g-m)/(g-e/2)
  have zn : 0 ≤ z := div_nonneg (sub_nonneg.mpr hg) hd.le
  have zu : z < 1 := (div_lt_one hd).mpr (by linarith)
  have zz : z*(g-e/2) = g-m := div_mul_cancel₀ _ hd.ne'
  have hmn : 0 ≤ m := by linarith
  have leM : m ≤ 1 := by linarith
  have pos : 0 < 1-r*z := by
    rcases hr with rfl|⟨rfl,-⟩ <;> linarith
  have aw : (1-r*z)*W ≤ w := by linarith only [hw,zz,mul_le_mul_of_nonneg_left hw' zn]
  have ab : (1-r*z)*B ≤ b := by linarith only [hb,zz,mul_le_mul_of_nonneg_left hb' zn]
  have hw0 := mul_pos pos A.w0
  have hb0 := mul_pos pos A.b0
  obtain ⟨c,pos',hh,cmp⟩ := meeting_factor hmn hg hM hl ht zn zu.le he (by linarith) zz hr
  have hg0 := hmn.trans hg
  have pair0 := add_nonneg (h_nn hg0) (h_nn (hg0.trans hM))
  have f0 := mul_pos (mul_pos A.p0 A.w0) A.b0
  refine ⟨A.p0,hw0.trans_le aw,hb0.trans_le ab,leM,ht,?_⟩
  calc
    m-e/2 = (1-z)*(g-e/2) := by linarith only [zz]
    _ ≤ (1-z)*(p*W*B*(h g+h M)) :=
      mul_le_mul_of_nonneg_left A.bound (sub_nonneg.mpr zu.le)
    _ ≤ (1-r*z)*(1-r*z)*c * (p*W*B*(h g+h M)) :=
      mul_le_mul_of_nonneg_right cmp (mul_nonneg f0.le pair0)
    _ = p*((1-r*z)*W)*((1-r*z)*B)*(c*(h g+h M)) := by ring
    _ ≤ p*w*b*(h m+h L) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left aw A.p0.le)
        ab hb0.le (mul_pos A.p0 (hw0.trans_le aw)).le) hh (mul_nonneg pos' pair0)
          (mul_pos (mul_pos A.p0 (hw0.trans_le aw)) (hb0.trans_le ab)).le

theorem ridge_down (A : ridge e q t g)
    (he : 0 ≤ e) (hm : e/2 < m) (hg : m ≤ g)
    (hM : g ≤ 1-meet e t g-e/2) (ht : 0 ≤ meet e t m)
    (hw : g-e/2 ≤ 3*r*(right e t (meet e t g)))
    (hb : g-e/2 ≤ 3*r*(meet e t g-e))
    (hr : Compensation r m g e) :
    ridge e q t m := by
  unfold ridge face at A ⊢
  exact A.slide he hm hg hM (by unfold meet; linarith)
    (by linarith) (by unfold right meet; ring) (by unfold meet; ring) hw hb hr

theorem Bounds.ridge_all {d : ℝ} (A : Bounds e q d) (hd : Slope e d)
    (hn : 0 ≤ e) (he : e ≤ 0.24)
    (hm : e/2 < m) (hl : m+e/2 ≤ meet e (weight m) m) :
    ridge e q (weight m) m := by
  unfold weight at hl ⊢
  split_ifs at hl ⊢ with h1 h2
  · apply ridge_down (r:=1/4) (A.first_tip hn he) hn hm h1.le _ _ _ _ (.inl rfl)
    all_goals unfold meet at hl; dsimp only [right,meet]; linarith
  · have cut {g : ℝ} (hg : g ≤ 0.25) (hl' : m ≤ g) (hx : 0.13 ≤ e) :
        Compensation (1/3) m g e := by
      refine .inr ⟨rfl,.inr ?_⟩
      linarith only [mul_le_mul_of_nonneg_right (not_lt.mp h1)
        (show 0 ≤ g-e/2 by linarith),hx,hg]
    rcases le_or_gt e 0.13 with h3|h3
    · apply ridge_down (r:=1/4) (A.second_tip hd hn he) hn hm h2.le _ _ _ _ (.inl rfl)
      all_goals unfold meet at hl; dsimp only [right,meet]; linarith
    rcases le_or_gt e (4/19) with h4|h4
    · apply ridge_down (r:=1/3) (A.second_tip hd hn he) hn hm h2.le _ _ _ _
        (cut le_rfl h2.le h3.le)
      all_goals unfold meet at hl; dsimp only [right,meet]; linarith
    unfold meet at hl
    have ha : m ≤ 0.5-1.1875*e := by linarith
    apply ridge_down (r:=1/3) (A.middle_tip h4.le he) hn hm ha _ _ _ _
      (cut (by linarith) ha h3.le)
    all_goals dsimp only [right,meet]; linarith
  · have cut : Compensation (1/3) m (0.5-1.125*e) e := by
      refine .inr ⟨rfl,?_⟩
      rcases le_or_gt e 0.093 with he'|he'
      · exact .inl ⟨by linarith,by linarith⟩
      right
      linarith only [mul_le_mul_of_nonneg_right (not_lt.mp h2)
        (show 0 ≤ 0.5-1.125*e-e/2 by linarith),he']
    refine ridge_down (r:=1/3) (A.third_tip he) hn hm ?_ ?_ ?_ ?_ ?_ cut
    all_goals unfold meet at hl; try simp only [right,meet]
    all_goals linarith

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Bounds.ridge_all
