import Reservations.CertInterpolation
import Reservations.CertCoordinates

/-!
# Derivative bounds for interpolation of independent trials

All derivatives here are with respect to a coordinate on the unit
interval. A mixture of two functions valued in [0,A] has derivative
cost at most A times the absolute slope of the mixing probability.
The second derivative pays for two differences of first derivatives.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mean
open Set
set_option maxHeartbeats 900000

abbrev I := Icc (0:ℝ) 1

structure LinearRate (p : ℝ → ℝ) (r : ℝ) : Prop where
  line : ∀ t ∈ I, p t = affL t (p 0) (p 1)
  rate : |p 1 - p 0| ≤ r

structure Trial (p : ℝ → ℝ) (r : ℝ) : Prop extends LinearRate p r where
  range : ∀ t ∈ I, 0 ≤ p t ∧ p t ≤ 1

def Bounds (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ g h : ℝ → ℝ, ∀ t ∈ I, HasDerivWithinAt f (g t) I t ∧
    HasDerivWithinAt g (h t) I t ∧ (0 ≤ f t ∧ f t ≤ A) ∧ |g t| ≤ B ∧ |h t| ≤ C

theorem LinearRate.deriv {p : ℝ → ℝ} {r t : ℝ} (hp : LinearRate p r) (ht : t ∈ I) :
    HasDerivWithinAt p (p 1 - p 0) I t := by
  have h : HasDerivAt (fun u => affL u (p 0) (p 1)) (p 1 - p 0) t := by
    unfold affL
    convert (((hasDerivAt_id' t).const_sub 1).mul_const (p 0)).add
      ((hasDerivAt_id' t).mul_const (p 1)) using 1
    ring
  exact h.hasDerivWithinAt.congr (fun x hx => hp.line x hx) (hp.line t ht)

theorem LinearRate.bounds {p : ℝ → ℝ} {r A : ℝ} (hp : LinearRate p r)
    (hr : ∀ t ∈ I, 0 ≤ p t ∧ p t ≤ A) : Bounds p A r 0 := by
  refine ⟨fun _ => p 1-p 0, fun _ => 0, fun t ht => ?_⟩
  exact ⟨hp.deriv ht,(hasDerivAt_const t _).hasDerivWithinAt,hr t ht,hp.rate,by simp⟩

theorem Trial.const {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) : Trial (fun _ => c) 0 := by
  refine ⟨⟨?_,by simp⟩,fun _ _ => hc⟩
  intro t _
  unfold affL
  ring

theorem Bounds.const {c A : ℝ} (hc : 0 ≤ c ∧ c ≤ A) :
    Bounds (fun _ => c) A 0 0 := by
  exact ⟨fun _ => 0, fun _ => 0, fun t _ => ⟨(hasDerivAt_const t c).hasDerivWithinAt,
    (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt,hc,by simp,by simp⟩⟩

theorem Bounds.weaken {f : ℝ → ℝ} {A B C B' C' : ℝ}
    (hf : Bounds f A B C) (hB : B ≤ B') (hC : C ≤ C') : Bounds f A B' C' := by
  obtain ⟨g,h,H⟩ := hf
  refine ⟨g,h,fun t ht => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := H t ht
  exact ⟨h₁,h₂,h₃,h₄.trans hB,h₅.trans hC⟩

theorem Bounds.compl {f : ℝ → ℝ} {B C : ℝ} (hf : Bounds f 1 B C) :
    Bounds (fun t => 1 - f t) 1 B C := by
  obtain ⟨g,h,H⟩ := hf
  refine ⟨fun t => -g t,fun t => -h t,fun t ht => ?_⟩
  obtain ⟨h₁,h₂,⟨h₀,h₃⟩,h₄,h₅⟩ := H t ht
  exact ⟨h₁.const_sub 1,h₂.neg,⟨sub_nonneg.mpr h₃,sub_le_self _ h₀⟩,
    by simpa only [abs_neg] using h₄,by simpa only [abs_neg] using h₅⟩

theorem abs_mul_bound {x y a b : ℝ} (ha : |x| ≤ a) (hb : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_add_bound {x y a b : ℝ} (ha : |x| ≤ a) (hb : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le x y).trans (add_le_add ha hb)

theorem abs_sub_bound {x y a b : ℝ} (ha : |x| ≤ a) (hb : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub x y).trans (add_le_add ha hb)

theorem Bounds.prod {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : Bounds f A B C) (hg : Bounds g D E F) :
    Bounds (fun t => f t * g t) (A*D) (B*D+A*E) (C*D+2*B*E+A*F) := by
  obtain ⟨f₁,f₂,H⟩ := hf
  obtain ⟨g₁,g₂,G⟩ := hg
  refine ⟨fun t => f₁ t*g t+f t*g₁ t, fun t => f₂ t*g t+2*f₁ t*g₁ t+f t*g₂ t,
    fun t ht => ?_⟩
  obtain ⟨df,ddf,⟨hf₀,hf₁⟩,hf₂,hf₃⟩ := H t ht
  obtain ⟨dg,ddg,⟨hg₀,hg₁⟩,hg₂,hg₃⟩ := G t ht
  have ha : |f t| ≤ A := (abs_of_nonneg hf₀).trans_le hf₁
  have hb : |g t| ≤ D := (abs_of_nonneg hg₀).trans_le hg₁
  refine ⟨df.mul dg,?_,⟨mul_nonneg hf₀ hg₀,mul_le_mul hf₁ hg₁ hg₀ (hf₀.trans hf₁)⟩,
    abs_add_bound (abs_mul_bound hf₂ hb) (abs_mul_bound ha hg₂),?_⟩
  · convert (ddf.mul dg).add (df.mul ddg) using 1
    ring
  · exact abs_add_bound (abs_add_bound (abs_mul_bound hf₃ hb)
      (abs_mul_bound (abs_mul_bound (by norm_num : |(2:ℝ)| ≤ 2) hf₂) hg₂))
      (abs_mul_bound ha hg₃)

theorem Bounds.curvature {f g j : ℝ → ℝ} {A B C D E F G H J K : ℝ}
    (hf : Bounds f A B C) (hg : Bounds g D E F) (hj : Bounds j G H J)
    (h : C+F+J ≤ K) : Curvature (fun t => f t - g t - j t) K := by
  obtain ⟨f₁,f₂,X⟩ := hf
  obtain ⟨g₁,g₂,Y⟩ := hg
  obtain ⟨j₁,j₂,Z⟩ := hj
  refine ⟨fun t ht => (((X t ht).1.sub (Y t ht).1).sub (Z t ht).1).continuousWithinAt,
    fun t => f₁ t-g₁ t-j₁ t,fun t => f₂ t-g₂ t-j₂ t,?_⟩
  intro t ht
  have hI : I ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  obtain ⟨hx,hx',_,_,hX⟩ := X t ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hy,hy',_,_,hY⟩ := Y t ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hz,hz',_,_,hZ⟩ := Z t ⟨ht.1.le,ht.2.le⟩
  exact ⟨((hx.sub hy).sub hz).hasDerivAt hI,((hx'.sub hy').sub hz').hasDerivAt hI,
    (le_abs_self _).trans ((abs_sub_bound (abs_sub_bound hX hY) hZ).trans h)⟩

end Reservations.Exterior.CertKernel.Mean
