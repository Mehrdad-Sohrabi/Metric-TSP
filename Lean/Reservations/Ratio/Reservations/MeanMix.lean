import Reservations.MeanBounds

/-!
# Slope and curvature of a sequence of trials

Two independently moving trials add at most twice the product of their
absolute slopes to the curvature of the failure probability. Their
contribution for a bounded charge is at most four times this product,
multiplied by the charge range.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mean
open Set
set_option maxHeartbeats 1000000

def blend (p f g : ℝ → ℝ) (t : ℝ) := (1-p t)*f t+p t*g t

theorem abs_blend {x y p b : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hx : |x| ≤ b) (hy : |y| ≤ b) :
    |(1-p)*x+p*y| ≤ b := by
  have h := abs_add_bound
    (abs_mul_bound (le_of_eq (abs_of_nonneg (sub_nonneg.mpr hp.2))) hx)
    (abs_mul_bound (le_of_eq (abs_of_nonneg hp.1)) hy)
  exact h.trans_eq (by ring)

theorem Bounds.mix {p f g : ℝ → ℝ} {r A B C : ℝ} (hp : Trial p r)
    (hf : Bounds f A B C) (hg : Bounds g A B C) :
    Bounds (blend p f g) A (B+r*A) (C+4*r*B) := by
  obtain ⟨f₁,f₂,H⟩ := hf
  obtain ⟨g₁,g₂,G⟩ := hg
  let v := p 1-p 0
  refine ⟨fun t => (1-p t)*f₁ t+p t*g₁ t+v*(g t-f t),
    fun t => (1-p t)*f₂ t+p t*g₂ t+2*v*(g₁ t-f₁ t),fun t ht => ?_⟩
  obtain ⟨df,ddf,⟨hf₀,hf₁⟩,hf₂,hf₃⟩ := H t ht
  obtain ⟨dg,ddg,⟨hg₀,hg₁⟩,hg₂,hg₃⟩ := G t ht
  have dp := hp.deriv ht
  have hr : |v| ≤ r := hp.rate
  have pp := hp.range t ht
  have hv : |g t - f t| ≤ A := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨?_,?_,?_,abs_add_bound (abs_blend pp hf₂ hg₂) (abs_mul_bound hr hv),?_⟩
  · unfold blend
    convert ((dp.const_sub 1).mul df).add (dp.mul dg) using 1
    unfold v
    ring
  · convert (((dp.const_sub 1).mul ddf).add (dp.mul ddg)).add
      ((dg.sub df).const_mul v) using 1
    unfold v
    ring
  · unfold blend
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr pp.2) hf₀) (mul_nonneg pp.1 hg₀),?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left hf₁ (sub_nonneg.mpr pp.2))
      (mul_le_mul_of_nonneg_left hg₁ pp.1)).trans_eq (by ring)
  · have hx := abs_add_bound (abs_blend pp hf₃ hg₃)
      (abs_mul_bound (abs_mul_bound (by norm_num : |(2:ℝ)| ≤ 2) hr) (abs_sub_bound hg₂ hf₂))
    exact hx.trans_eq (by ring)

theorem Trial.opp {p : ℝ → ℝ} {r : ℝ} (hp : Trial p r) :
    Trial (fun t => 1-p t) r := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t ht
    rw [hp.line t ht]
    unfold affL
    ring
  · rw [show 1-p 1-(1-p 0) = -(p 1-p 0) by ring,abs_neg]
    exact hp.rate
  · exact fun t ht => ⟨sub_nonneg.mpr (hp.range t ht).2,sub_le_self _ (hp.range t ht).1⟩

theorem Trial.bound {p : ℝ → ℝ} {r : ℝ} (hp : Trial p r) : Bounds p 1 r 0 :=
  hp.bounds hp.range

theorem Trial.power {p : ℝ → ℝ} {r : ℝ} (hp : Trial p r) (m : ℕ) :
    Bounds (fun t => (p t)^m) 1 (m*r) ((m*r)^2) := by
  induction m with
  | zero => simpa using Bounds.const (c:=1) (A:=1) ⟨zero_le_one, le_rfl⟩
  | succ m ih =>
    simp only [pow_succ (p _),Nat.cast_succ]
    have h := Bounds.prod ih hp.bound
    rw [one_mul] at h
    exact h.weaken (by ring_nf;exact le_rfl) (by nlinarith [sq_nonneg r])

theorem Trial.rate_nonneg {p : ℝ → ℝ} {r : ℝ} (hp : Trial p r) : 0 ≤ r :=
  (abs_nonneg _).trans hp.rate

theorem failure_bound {d : ℝ} {q₂ q₃ p : ℝ → ℝ} {x y r : ℝ}
    (hd : 0 ≤ d ∧ d ≤ 1) (h₂ : Trial q₂ x) (h₃ : Trial q₃ y) (hp : Trial p r)
    (hxy : x+y ≤ 0.01) (k m : ℕ) (hm : (m:ℝ)*r ≤ 0.01) :
    Bounds (fun t => 1-d*(1-q₂ t)*(1-q₃ t)*(if k = 0 then (1-p t)^m else 0))
      1 0.02 0.00035 := by
  have hzero : Bounds (fun t => if k = 0 then (1-p t)^m else 0) 1 0.01 0.0001 := by
    by_cases h : k = 0
    · simp only [ite_eq_left h]
      exact (hp.opp.power m).weaken hm (by
        have hlo := mul_nonneg (Nat.cast_nonneg m) hp.rate_nonneg
        nlinarith only [mul_nonneg hlo (sub_nonneg.mpr hm),hm])
    · simp only [ite_eq_right h]
      exact (Bounds.const (c:=0) (A:=1) ⟨le_rfl,zero_le_one⟩).weaken (by norm_num) (by norm_num)
  have hd' := Bounds.const hd
  have h := Bounds.prod (Bounds.prod (Bounds.prod hd' h₂.opp.bound) h₃.opp.bound) hzero
  simp only [zero_mul,one_mul,add_zero,zero_add,mul_one,mul_zero] at h
  refine Bounds.compl (h.weaken (by linarith) ?_)
  have h₁ : (x+y)^2 ≤ (0.01:ℝ)^2 :=
    pow_le_pow_left₀ (add_nonneg h₂.rate_nonneg h₃.rate_nonneg) hxy 2
  nlinarith only [h₁,sq_nonneg (x-y),hxy]

end Reservations.Exterior.CertKernel.Mean
