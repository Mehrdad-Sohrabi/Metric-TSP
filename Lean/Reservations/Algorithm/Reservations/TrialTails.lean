import Reservations.Trial

/-!
# Upper bounds on the two initial failure probabilities

For the Poisson comparison we remove a largest parameter and add it to
a Poisson variable of mean v. At total mean at most 0.62 a quadratic
lower bound on the exponential proves that this operation increases
the upper tail at two. This gives a finite induction with no passage
to the limit.
-/
noncomputable section
namespace Reservations.Exterior.Exchange.Trial
open Finset
set_option maxHeartbeats 1500000
variable {I : Type} [DecidableEq I] {D : Finset I} {r : I → ℝ}

theorem first_second (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    tail D r 2 ≤ (∑ i ∈ D, r i) - tail D r 1 ∧
    (∑ i ∈ D, r i) - tail D r 1 ≤ (∑ i ∈ D, r i)^2 / 2 ∧
    tail D r 1 ≤ (∑ i ∈ D, r i) := by
  induction D using Finset.induction_on with
  | empty => simp [tail,none,once]
  | @insert i D hi ih =>
    obtain ⟨h2,h1,h⟩ := ih
    have hp := nonneg (D := D) hr (show 1 ≤ 2 by decide)
    have hq := nonneg (D := D) hr (show 2 ≤ 2 by decide)
    rw [sum_insert hi,recurrence hi (show 2 ≤ 2 by decide),
      recurrence hi (show 1 ≤ 2 by decide)]
    have hz : tail D r 0 = 1 := by simp [tail]
    norm_num [hz]
    refine ⟨?_,?_,?_⟩
    · linarith only [h2,mul_nonneg (hr i).1 hq]
    · nlinarith only [h1,mul_le_mul_of_nonneg_left h (hr i).1,sq_nonneg (r i)]
    · linarith only [h,mul_nonneg (hr i).1 hp]

theorem odds_bound (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    {a : ℝ} (hm : ∀ i ∈ D, r i ≤ a) :
    (1-a) * once D r ≤ (∑ i ∈ D, r i) * none D r := by
  rw [once,mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have eq : none D r = (1-r i)*none (D.erase i) r := by
    have h := none_insert (r := r) (notMem_erase i D)
    rwa [insert_erase hi] at h
  rw [eq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (hm i hi) _) (none_nonneg (fun j => (hr j).2))) (hr i).1

private theorem smooth {a v m z y : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hm : 0 ≤ m) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (cap : v + a + m ≤ 0.62) (odds : (1-a)*y ≤ m*z) :
    (1+(v+a))*z + y ≤ Real.exp a * ((1+v)*((1-a)*z) + (a*z + (1-a)*y)) := by
  have a1 : 0 < 1-a := by linarith
  have h1 : (1-a)*(v*z+y) ≤ (v+m)*z := by
    linarith only [odds,mul_nonneg ha (mul_nonneg hv hz)]
  have h2 : (1+a)*(v+m) ≤ 1-a := by
    nlinarith only [mul_le_mul_of_nonneg_left cap (by linarith : 0 ≤ 1+a),sq_nonneg (a-0.31)]
  have h3 : (1+a)*(v*z+y) ≤ z := by
    apply le_of_mul_le_mul_left _ a1
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1+a)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hz)
  have pos : 0 ≤ ((1+v)*((1-a)*z) + (a*z + (1-a)*y)) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg ha) pos)
  linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg a)]

theorem poisson_step (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (v : ℝ) (hv : 0 ≤ v) (small : v + (∑ i ∈ D,r i) ≤ 0.62) :
    1 + v + (∑ i ∈ D, r i) ≤ Real.exp (∑ i ∈ D, r i) * ((1+v)*none D r + once D r) := by
  induction D using Finset.strongInductionOn generalizing v with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|hd
    · simp [none,once]
    obtain ⟨i,hi,hm⟩ := exists_max_image D r hd
    let E := D.erase i
    have hsum : ∑ i ∈ D, r i = r i + ∑ j ∈ E, r j := (add_sum_erase _ r hi).symm
    rw [hsum,← add_assoc] at small
    have recurs := ih E (erase_ssubset hi) (v+r i) (add_nonneg hv (hr i).1) small
    have sm := smooth (hr i).1 hv (sum_nonneg (s := E) (fun j _ => (hr j).1))
      (none_nonneg (D := E) (fun j => (hr j).2)) (once_nonneg (D := E) hr)
      small (odds_bound hr fun j hj => hm j (mem_of_mem_erase hj))
    have no := none_insert (r := r) (notMem_erase i D)
    have on := once_insert (r := r) (notMem_erase i D)
    rw [insert_erase hi] at no on
    rw [no,on,hsum,add_comm (r i) (∑ j ∈ E,r j),Real.exp_add,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sm (Real.exp_pos _).le)
    linarith only [recurs]

theorem poisson (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (small : (∑ i ∈ D,r i) ≤ 0.62) :
    tail D r 2 ≤ 1 - (1 + ∑ i ∈ D, r i) * Real.exp (-(∑ i ∈ D, r i)) := by
  have h := poisson_step hr 0 le_rfl (D := D) (by simpa using small)
  rw [Real.exp_neg,← div_eq_mul_inv]
  simp only [add_zero,one_mul] at h
  have le := (div_le_iff₀ (Real.exp_pos (∑ i ∈ D,r i))).mpr
    (by rw [mul_comm]; exact h : 1 + (∑ i ∈ D,r i) ≤
      (none D r + once D r) * Real.exp (∑ i ∈ D,r i))
  norm_num [tail]
  linarith only [le]


def poly (u : ℝ) := u^2/2-u^3/3+u^4/8

theorem polynomial {u : ℝ} (hu : 0 ≤ u) :
    1 - (1+u)*Real.exp (-u) ≤ poly u := by
  let F (t : ℝ) := t^2/2-t^3/3+t^4/8 + (1+t)*Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt F (t*((1-t+t^2/2)-Real.exp (-t))) t := by
    have h := hasDerivAt_id' t
    have h' := ((((h.pow 2).div_const 2).sub ((h.pow 3).div_const 3)).add
      ((h.pow 4).div_const 8)).add ((h.const_add 1).mul h.neg.exp)
    convert h' using 1
    simp only [Pi.neg_apply]
    push_cast
    ring
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(hd t).deriv,Real.exp_neg]
      apply mul_nonneg ht'
      apply sub_nonneg.mpr
      rw [inv_eq_one_div,div_le_iff₀ (Real.exp_pos t)]
      have hpos : 0 ≤ 1-t+t^2/2 := by nlinarith [sq_nonneg (t-1)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg ht') hpos)
      linarith only [sq_nonneg (t^2)]
  have hv := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp [F] at hv
  unfold poly
  linarith

theorem poly_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : poly x ≤ poly y := by
  have hd (t : ℝ) : HasDerivAt poly (t*(1-t+t^2/2)) t := by
    have f := hasDerivAt_id' t
    have eq := (((f.pow 2).div_const 2).sub ((f.pow 3).div_const 3)).add ((f.pow 4).div_const 8)
    unfold poly
    convert eq using 1
    push_cast
    ring
  have hm : MonotoneOn poly (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      exact mul_nonneg (interior_subset ht) (by nlinarith [sq_nonneg (t-1)])
  exact hm (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (hx.trans h)) h

theorem decimals {b : ℝ} (hb : b ≤ 1) :
    (0.60 ≤ b → poly (0.62*b) ≤ 0.155*b^2) ∧
    (0.90 ≤ b → poly (0.62*b) ≤ 0.145*b^2) := by
  have eq : poly (0.62*b) = (0.62^2/2 - 0.62^3*b/3 + 0.62^4*b^2/8)*b^2 := by
    unfold poly; ring
  rw [eq]
  constructor
  · intro h
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb)]
  · intro h
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb)]

theorem estimates (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    {lam b : ℝ} (hl : lam ≤ 0.62) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (mean : ∑ i ∈ D, r i = lam*b) :
    tail D r 2 ≤ lam*b - tail D r 1 ∧
    lam*b - tail D r 1 ≤ (lam*b)^2/2 ∧
    tail D r 2 ≤ 1-(1+lam*b)*Real.exp (-(lam*b)) ∧
    tail D r 2 ≤ poly (lam*b) ∧
    (0.60 ≤ b → tail D r 2 ≤ 0.155*b^2) ∧
    (0.90 ≤ b → tail D r 2 ≤ 0.145*b^2) := by
  have hn : 0 ≤ lam*b := mean ▸ sum_nonneg fun i _ => (hr i).1
  have hu := mul_le_mul_of_nonneg_right hl hb
  have hcap : (∑ i ∈ D, r i) ≤ 0.62 := by linarith only [mean,hu,hb']
  have h := poisson hr hcap
  have h' := first_second (D := D) hr
  rw [mean] at h h'
  have hh := h.trans (polynomial hn)
  have final := hh.trans (poly_mono hn hu)
  exact ⟨h'.1,h'.2.1,h,hh,fun h => final.trans ((decimals hb').1 h),
    fun h => final.trans ((decimals hb').2 h)⟩

end Reservations.Exterior.Exchange.Trial
