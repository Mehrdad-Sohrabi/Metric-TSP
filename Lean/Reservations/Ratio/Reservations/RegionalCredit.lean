import Reservations.NonmixedActual

/-! Retain the conditional increment in the two nonmixed rows of §5. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap Exchange Trees Score Trees.RegionList
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600

/-- Cap the coefficient of the base demand at one before substituting the
worst exit loss. The smaller rate still pays for the actual increment. -/
theorem keep_increment {e p A T B Q r : ℝ} (he : 0 ≤ e) (hi : e < 2)
    (lo : 0.4 ≤ e ∨ 3 ≤ r) (hp' : p ≤ 2+e)
    (hp : 2+e/2 ≤ p) (ha : A ≤ 2+e) (ht : 0 ≤ T) (hb : 0 ≤ B)
    (hq : 0 ≤ Q) (hr : 2.6 ≤ r)
    (pay : (1-e/2)*(A-(2+e-p)-T+B)/p ≤ Q) :
    min 1 (Score.scale r e)*(A-e/2-T) + min 1 (2.6*(1-e/2)/p)*B ≤ r*Q := by
  have ep : 0 < 2-e := sub_pos.mpr hi
  have den : 0 < 4+e := by linarith
  have pos : 0 < p := by linarith
  rcases le_or_gt 0.4 e with lo'|low
  case inr =>
    have rate := lo.resolve_left low.not_ge
    have hl : 1 ≤ Score.scale r e := by
      rw [Score.scale,le_div_iff₀ den]
      linarith only [low,mul_le_mul_of_nonneg_right rate ep.le]
    rw [min_eq_left hl,one_mul]
    have target := mul_le_of_le_one_left hb (min_le_left 1 (2.6*(1-e/2)/p))
    by_cases pos' : 0 ≤ A-(2+e-p)-T+B
    · have h1 : p ≤ r*(1-e/2) := by
        linarith only [hp',low,mul_le_mul_of_nonneg_right rate (show 0 ≤ 1-e/2 by linarith)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left pay (by linarith))
      rw [← mul_div_assoc,le_div_iff₀ pos,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hp,target]) pos.le).trans
        ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right h1 pos'))
    linarith only [hp,target,pos',mul_nonneg (by linarith : 0 ≤ r) hq]
  let u := min r ((4+e)/(2-e))
  have hu : 2.6 ≤ u := le_min hr ((le_div_iff₀ ep).mpr (by linarith))
  have cap : Score.scale u e = min 1 (Score.scale r e) := by
    unfold Score.scale u
    rw [min_mul_of_nonneg _ _ ep.le,div_mul_cancel₀ _ ep.ne',
      ← min_div_div_right den.le,div_self den.ne',min_comm]
  have core : (1-e/2)*(A-(2+e-p)-T)/(2+e-(2+e-p)) ≤ Q-(1-e/2)*B/p := by
    rw [show 2+e-(2+e-p) = p by ring,le_sub_iff_add_le,← add_div,← mul_add]
    exact pay
  have base := substitute (by linarith : 0 ≤ e) hi.le (by linarith : 2+e-p ≤ e/2)
    ha ht core u (by linarith)
  have coeff : min 1 (2.6*(1-e/2)/p) ≤ u*(1-e/2)/p := by
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (by linarith)) pos.le)
  rw [← cap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (min_le_left r ((4+e)/(2-e))) hq)
  change _ ≤ u*Q
  rw [mul_sub u Q,← mul_div_assoc,← mul_assoc u] at base
  have credit := mul_le_mul_of_nonneg_right coeff hb
  rw [div_mul_eq_mul_div] at credit
  exact (add_le_add le_rfl credit).trans (le_sub_iff_add_le.mp base)

theorem credit_first {e A D r Q B φ : ℝ} (ha : A ≤ 2+e) (hd : 0 ≤ D)
    (h : min 1 (Score.scale r e)*(A-e/2-((φ-1/2)*e+D)) + B ≤ Q) :
    A+B ≤ Q+max (φ*e) (regionPrice r e φ)+D := by
  rcases le_total 1 (Score.scale r e) with hr|hr
  · rw [min_eq_left hr,one_mul] at h
    linarith only [h,le_max_left (φ*e) (regionPrice r e φ)]
  rw [min_eq_right hr] at h
  have m := le_max_right (φ*e) (regionPrice r e φ)
  unfold regionPrice at m ⊢
  linarith only [m,h,mul_le_mul_of_nonneg_right hr hd,
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ha)]

theorem credit_last {e A A' D r Q B φ : ℝ} (ha : A ≤ 2+e)
    (hA : A-(2+e-A)/2 ≤ A') (hd : 0 ≤ D)
    (hr : 0 ≤ Score.scale r e) (hr' : Score.scale r e ≤ 2/3)
    (h : min 1 (Score.scale r e)*(A'-e/2-((φ-1/2)*e+D)) + B ≤ Q) :
    A+B ≤ Q+max (φ*e) (regionPrice r e φ)+D := by
  rw [min_eq_right (show Score.scale r e ≤ 1 by linarith),← sub_sub] at h
  have h' := third_row (φ := φ) hr hr' hd ha hA (le_sub_iff_add_le.mpr h)
  linarith only [h',le_max_right (φ*e) (regionPrice r e φ)]

section
variable {ι : Type*} (S : Finset ι) (b w : ι → ℝ) (e : ℝ)

/-- Cap all rates at the same candidate breakpoint before charging the
total possible loss of conditional mass. Zero is also available. -/
def secured :=
  (insert 0 (S.image w)).sup' (insert_nonempty _ _) fun t =>
    (∑ i ∈ S, b i * min t (w i)) - t*(e/2)

theorem secured_le {p : ℝ} {m : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hm : ∀ i ∈ S, 0 ≤ m i)
    (hb : ∀ i ∈ S, m i ≤ b i)
    (loss : (∑ i ∈ S, (b i - m i)) ≤ 2+e-p) (hp : 2+e/2 ≤ p) :
    secured S b w e ≤ ∑ i ∈ S, m i*w i := by
  rw [secured, Finset.sup'_le_iff]
  intro t ht
  refine sub_le_iff_le_add.mpr ?_
  have h : 0 ≤ t := by
    rcases mem_insert.mp ht with h|h
    · exact h.ge
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hw i hi
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (loss.trans (by linarith only [hp] : 2+e-p ≤ e/2)) h))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have a := mul_le_mul_of_nonneg_left (min_le_right t (w i)) (hm i hi)
  have d := mul_le_mul_of_nonneg_right (min_le_left t (w i)) (sub_nonneg.mpr (hb i hi))
  linarith only [a,d]

/-- The loss of attachment mass and the smaller denominator are coupled.
Use one maximizing breakpoint in both terms. At a larger exit mean,
each extra unit of attachment restores the breakpoint rate as well. -/
theorem secured_scaled {p A T Q r : ℝ} {m : ι → ℝ}
    (he : 0 ≤ e) (hi : e < 2) (hp : 2+e/2 ≤ p) (ha : A ≤ 2+e) (ht : 0 ≤ T)
    (hr : 0 ≤ r) (total : (∑ i ∈ S, b i) ≤ 2+e)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hm : ∀ i ∈ S, 0 ≤ m i)
    (hb : ∀ i ∈ S, m i ≤ b i) (loss : (∑ i ∈ S, (b i-m i)) ≤ 2+e-p)
    (pay : (1-e/2)*(A-(2+e-p)-T+(∑ i ∈ S, m i*w i))/p ≤ Q) :
    Score.scale r e*(A-e/2-T+secured S b w e) ≤ r*Q := by
  obtain ⟨t,ht',eq⟩ := exists_mem_eq_sup' (insert_nonempty 0 (S.image w))
    (fun t => (∑ i ∈ S, b i * min t (w i)) - t*(e/2))
  have h : 0 ≤ t := by
    rcases mem_insert.mp ht' with h|h
    · exact h.ge
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hw i hi
  let V := ∑ i ∈ S, b i * min t (w i)
  have cap : V ≤ (2+e)*t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right total h)
    rw [sum_mul]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (min_le_left _ _) ((hm i hi).trans (hb i hi))
  have low : V ≤ (∑ i ∈ S, m i*w i) + t*(2+e-p) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left loss h))
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (min_le_right t (w i)) (hm i hi),
      mul_le_mul_of_nonneg_right (min_le_left t (w i)) (sub_nonneg.mpr (hb i hi))]
  have cmp : (A-e/2-T+(V-t*(e/2)))/(2+e/2) ≤
      (A-(2+e-p)-T+(∑ i ∈ S, m i*w i))/p := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr hp)
      (show 0 ≤ 2+e-A+T+((2+e)*t-V) by linarith only [ha,ht,cap]),
      mul_le_mul_of_nonneg_right low (by linarith : 0 ≤ 2+e/2)]
  have step := mul_le_mul_of_nonneg_left cmp (show 0 ≤ 1-e/2 by linarith)
  rw [← mul_div_assoc (1-e/2) _ (2+e/2),← mul_div_assoc (1-e/2) _ p] at step
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (step.trans pay) hr)
  rw [secured,eq,Score.scale,show 2+e/2 = (4+e)/2 by ring,div_div_eq_mul_div]
  unfold V
  exact le_of_eq (by ring)


end

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

def bonusAt (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) :=
  ∑ U ∈ listAt L P, prob hx ν P hp U*s.incrementAt (share P x U)

def retainedIncrement (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) :=
  min 1 (2.6*(1-excess x P/2)/exitMean x ν P) * bonusAt L hx ν s P hp

theorem conditional_payment (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hi : excess x P < 2)
    {s : Stage} (a : s.allowed (excess x P)) (hm : s.mix = false) :
    let e := excess x P
    let p := exitMean x ν P
    (1-e/2)*(demandAt L s P-(2+e-p)-(s0*e+tollAt L false P)+bonusAt L hx ν s P hp)/p ≤
      3/4*s.multiplier e*scoreAt L hx ν s P hp := by
  have ys (U) (hu : U ∈ listAt L P) :=
    actual_child L hx ν hν h.1 hi hp h.2.1 h.2.2.1 hu (h.2.2.2 U hu) a
  have hf := family_price P hx ν hν hP hi (listAt L P) (available L h.1)
    (list_disjoint L h.1) a (value L hx ν s P hp)
    h.2.2.2 (fun U hu => (ys U hu).1) (fun U hu => (ys U hu).2)
  dsimp only at hf
  have fee_eq : (∑ U ∈ listAt L P, fee s.mix (share P x U) (excess x U)) =
      tollAt L false P := by rw [hm]; rfl
  rw [fee_eq,sub_sub _ (∑ U ∈ listAt L P, lossJ s (share P x U)
    (touchingGain ν P U+excess x U/2)) _,← adjustedLoss,loss_plain L ν hm P,sub_zero,
    sub_sub _ (s0*excess x P) _] at hf
  exact hf

theorem retained_payment (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hi : excess x P < 2)
    {s : Stage} (a : s.allowed (excess x P)) (hm : s.mix = false)
    {r : ℝ} (hr : 2.6 ≤ r) (lo : 0.4 ≤ excess x P ∨ 3 ≤ r) :
    min 1 (Score.scale r (excess x P)) *
      (demandAt L s P-excess x P/2-(s0*excess x P+tollAt L false P)) +
      retainedIncrement L hx ν s P hp ≤
      r*(3/4*s.multiplier (excess x P)*scoreAt L hx ν s P hp) := by
  have ht : 0 ≤ s0*excess x P+tollAt L false P :=
    add_nonneg (mul_nonneg (by norm_num [s0,φ]) (excess_nn hx P hP)) (toll_nn L hx h false)
  have hb : 0 ≤ bonusAt L hx ν s P hp :=
    sum_nonneg fun _ _ => mul_nonneg (prob_nn hx ν hp _) (increment_nn _ _)
  have hq := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (mult_nn a))
    (score_nn L hx ν hν h hP hp hi a)
  have bounds := attachment_interval hx ν hν P hP hi
  refine keep_increment (excess_nn hx P hP) hi lo bounds.2 bounds.1
    (demand_bound L hx h.1 s) ht hb hq hr ?_
  exact conditional_payment L hx ν hν h hP hp hi a hm

def plainBill (e : ℝ) := if e ≤ (Column.y:ℝ) then φ*e else phiBill e

theorem tariff_with_increment (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hi : excess x P < 2) :
    (Column.cQ:ℝ)*(demandAt L .ordinary P +
      retainedIncrement L hx ν (nonmixed (excess x P)) P hp) ≤
      (Column.extCost:ℝ)*scoreAt L hx ν (nonmixed (excess x P)) P hp +
      (Column.cQ:ℝ)*(plainBill (excess x P)+tollAt L false P) := by
  have hq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have ht := toll_nn L hx h false
  have ha := demand_bound L hx h.1 .ordinary
  unfold nonmixed
  split
  · rename_i he
    have hs : Stage.ordinary.allowed (excess x P) := he
    have paid := retained_payment L hx ν hν h hP hp hi hs rfl
      (show 2.6 ≤ (Column.rH:ℝ) by norm_num [Column.rH])
      (Or.inr (by norm_num [Column.rH]))
    have h0 := score_nn L hx ν hν h hP hp hi hs
    have h1 : demandAt L .ordinary P + retainedIncrement L hx ν .ordinary P hp ≤
        (Column.rH:ℝ)*(3/4*cr .first*scoreAt L hx ν .ordinary P hp) +
          plainBill (excess x P) + tollAt L false P := by
      rw [multiplier] at paid
      rw [plainBill]
      split
      · rename_i hy
        rw [min_eq_left (early_scale (excess_nn hx P hP) hy),one_mul,s0] at paid
        linarith only [paid]
      rename_i hy
      have hh : 0.020 < excess x P := lt_of_le_of_lt (by norm_num [Column.y]) (lt_of_not_ge hy)
      rw [phiBill,ite_eq_right hh.not_ge,ite_eq_right hy,ite_eq_left he]
      exact credit_first (φ := φ) ha ht paid
    linarith only [mul_le_mul_of_nonneg_right common_rate.1 h0,mul_le_mul_of_nonneg_left h1 hq]
  · rename_i he
    have h1 := (lt_of_not_ge he).le
    have hy : (Column.y:ℝ) < excess x P := lt_of_lt_of_le (by norm_num [Column.y]) h1
    rw [plainBill,ite_eq_right hy.not_ge,phiBill,ite_eq_right (show ¬ excess x P ≤ 0.020 by linarith),
      ite_eq_right hy.not_ge,ite_eq_right he,ite_eq_left hi]
    have hs : Stage.last.allowed (excess x P) := ⟨h1,hi.le⟩
    have hr : 2.6 ≤ lateRate (excess x P) := by
      norm_num [lateRate,Column.rB,thirdFactor,cr]
      linarith only [hi]
    have paid := retained_payment L hx ν hν h hP hp hi hs rfl hr (Or.inl (by linarith))
    have hn : 0 ≤ Score.scale (lateRate (excess x P)) (excess x P) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hh := credit_last (φ := φ) ha (last_weight L hx h.1) ht hn
      (late_bounds h1 hi.le).2.2 paid
    have eq (q : ℝ) : lateRate (excess x P)*(3/4*Stage.last.multiplier (excess x P)*q) =
        (Column.rB:ℝ)*(3/4*cr .high*q) := by
      have hpos := third_pos h1 hi.le
      unfold lateRate multiplier thirdRate
      field_simp
    rw [eq] at hh
    have h0 := score_nn L hx ν hν h hP hp hi hs
    linarith only [mul_le_mul_of_nonneg_right common_rate.2.1 h0,mul_le_mul_of_nonneg_left hh hq]

end Reservations.Exterior.Controls.Region.Stage
#print axioms Reservations.Exterior.Controls.Region.Stage.tariff_with_increment
