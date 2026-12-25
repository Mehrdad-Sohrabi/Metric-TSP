import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-!
# Scalar ingredients for an independent §8 head-price check

The analytic definitions and lemmas below are extracted from ProposalSingle,
ProposalTaylor, ProposalLog, ProposalVertices and ProposalRational so that
the calculation can run without the full tree-distribution development.
The two scalar functions are those of ProposalFactor, with its definitions
from ProposalWeights, ProposalPoleRate, ProposalAverage, ProposalSecond
and ProposalScale. ProposalTodaySurviving uses definitional equality to
apply the estimates directly to the original project formulas.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Real
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200

def h (z : ℝ) := z * exp (-z)
def dh (z : ℝ) := (1-z) * exp (-z)
theorem h_deriv (z : ℝ) : HasDerivAt h (dh z) z := by
  have d := (hasDerivAt_id' z).mul (hasDerivAt_id' z).neg.exp
  convert d using 1
  · rfl
  simp only [dh,Pi.neg_apply]
  ring

theorem h_mono : MonotoneOn h (Set.Iic (1:ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic _)
  · exact fun t _ => (h_deriv t).continuousAt.continuousWithinAt
  · exact fun t _ => (h_deriv t).differentiableAt.differentiableWithinAt
  intro t ht
  rw [(h_deriv t).deriv]
  exact mul_nonneg (sub_nonneg.mpr (interior_subset ht)) (exp_pos _).le

theorem h_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ h z := mul_nonneg hz (exp_pos _).le

end Reservations.Exterior.Proposals.Small.Survivor
end

/-!
# Rational lower bound used by the §8 head-price vertex tests
The sign follows on the whole nonnegative half-line by differentiating
the product of the degree-seven polynomial with the exponential.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Real
set_option maxHeartbeats 2500000
set_option maxRecDepth 6600

def exp7 (z : ℝ) := 1-z+z^2/2-z^3/6+z^4/24-z^5/120+z^6/720-z^7/5040

theorem exp7_deriv (z : ℝ) :
    HasDerivAt exp7 (-exp7 z-z^7/5040) z := by
  have d := hasDerivAt_id' z
  have a := ((hasDerivAt_const z (1:ℝ)).sub d).add ((d.pow 2).div_const 2)
  have b := (a.sub ((d.pow 3).div_const 6)).add ((d.pow 4).div_const 24)
  have c := (b.sub ((d.pow 5).div_const 120)).add ((d.pow 6).div_const 720)
  convert c.sub ((d.pow 7).div_const 5040) using 1
  · rfl
  unfold exp7
  norm_num
  ring

theorem exp7_lower {x : ℝ} (hx : 0 ≤ x) : exp7 x ≤ exp (-x) := by
  let g := fun z : ℝ => exp7 z * exp z
  have deriv (z : ℝ) : HasDerivAt g (-(z^7/5040*exp z)) z := by
    convert (exp7_deriv z).mul (hasDerivAt_exp z) using 1
    ring
  have anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun z _ => (deriv z).continuousAt.continuousWithinAt
    · exact fun z _ => (deriv z).differentiableAt.differentiableWithinAt
    intro z hz
    rw [(deriv z).deriv]
    exact neg_nonpos.mpr (mul_nonneg (div_nonneg (pow_nonneg (interior_subset hz) 7)
      (by norm_num)) (exp_pos _).le)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  exact (anti (show (0:ℝ) ≤ 0 by norm_num) hx hx).trans_eq (by norm_num [g,exp7])

def h7 (x : ℝ) := x * exp7 x

theorem h7_lower {x : ℝ} (hx : 0 ≤ x) : h7 x ≤ h x :=
  mul_le_mul_of_nonneg_left (exp7_lower hx) hx

theorem h_concave : ConcaveOn ℝ (Set.Iic 1) h := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Iic _)
  · exact fun z _ => (h_deriv z).continuousAt.continuousWithinAt
  · exact fun z _ => (h_deriv z).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  rw [(h_deriv x).deriv,(h_deriv y).deriv,dh,dh]
  exact mul_le_mul (sub_le_sub_left hxy _) (exp_le_exp.mpr (neg_le_neg hxy))
    (exp_pos _).le (sub_nonneg.mpr (interior_subset hx))

end Reservations.Exterior.Proposals.Small.Survivor
end

/-!
# Closure of lower product estimates under convex combinations
Use the logarithm only after verifying strict positivity of the
endpoint quantities. This also covers combinations of weight zero.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Real
set_option maxHeartbeats 2000000

structure LogMix (a b x y z : ℝ) : Prop where
  pos₁ : 0 < x
  pos₂ : 0 < y
  pos : 0 < z
  bound : a*log x+b*log y ≤ log z

variable {a b x y z u v w : ℝ}

theorem LogMix.mk_of_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hx : 0 < x) (hy : 0 < y) (h : a*x+b*y ≤ z) : LogMix a b x y z := by
  have ht : 0 < a*x+b*y := (convex_Ioi (0:ℝ)) hx hy ha hb hs
  exact ⟨hx,hy,ht.trans_le h,
    le_trans (strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hs) (log_le_log ht h)⟩

theorem LogMix.mul (L : LogMix a b x y z) (R : LogMix a b u v w) :
    LogMix a b (x*u) (y*v) (z*w) := by
  refine ⟨mul_pos L.pos₁ R.pos₁,mul_pos L.pos₂ R.pos₂,mul_pos L.pos R.pos,?_⟩
  rw [log_mul L.pos₁.ne' R.pos₁.ne',log_mul L.pos₂.ne' R.pos₂.ne',log_mul L.pos.ne' R.pos.ne']
  linarith only [L.bound,R.bound]

theorem LogMix.propagate (L : LogMix a b x y z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) {k : ℝ} (hk : 0 < k)
    (hx : k ≤ x) (hy : k ≤ y) : k ≤ z := by
  apply (log_le_log_iff hk L.pos).mp
  calc
    log k = a*log k+b*log k := by rw [← add_mul,hs,one_mul]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left (log_le_log hk hx) ha)
      (mul_le_mul_of_nonneg_left (log_le_log hk hy) hb)).trans L.bound

theorem LogMix.poisson (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hx : x ≤ 1) (hy : y ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1)
    (hl : 0 < h x + h u) (hr : 0 < h y + h v) :
    LogMix a b (h x + h u) (h y + h v) (h (a*x+b*y) + h (a*u+b*v)) := by
  apply mk_of_le ha hb hs hl hr
  have h₁ : a*h x+b*h y ≤ h (a*x+b*y) := h_concave.2 hx hy ha hb hs
  have h₂ : a*h u+b*h v ≤ h (a*u+b*v) := h_concave.2 hu hv ha hb hs
  linarith only [h₁,h₂]

end Reservations.Exterior.Proposals.Small.Survivor
end

/-!
# Vertex-to-piece principle for §8
The five coordinates are the affine tree multiplier, the chosen
affine margin, the affine assignment multiplier (or 1), and the two
arguments of the Poisson singleton term. All constant factors may
be placed in the first coordinate.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
set_option maxHeartbeats 2000000
namespace Vertex

abbrev Point := Fin 5 → ℝ

def product (p : Point) := p 0 * p 1 * p 2 * (h (p 3) + h (p 4))
def lower (p : Point) := p 0 * p 1 * p 2 * (h7 (p 3) + h7 (p 4))

structure Pass (k : ℝ) (p : Point) : Prop where
  pos₀ : 0 < p 0
  pos₁ : 0 < p 1
  pos₂ : 0 < p 2
  cap₃ : p 3 ≤ 1
  cap₄ : p 4 ≤ 1
  test : k ≤ product p

structure RationalTest (k : ℝ) (p : Point) : Prop where
  pos₀ : 0 < p 0
  pos₁ : 0 < p 1
  pos₂ : 0 < p 2
  dom₃ : p 3 ∈ Set.Icc (0:ℝ) 1
  dom₄ : p 4 ∈ Set.Icc (0:ℝ) 1
  test : k ≤ lower p

variable {k : ℝ} {p q : Point}

theorem RationalTest.pass (H : RationalTest k p) : Pass k p := by
  refine ⟨H.pos₀,H.pos₁,H.pos₂,H.dom₃.2,H.dom₄.2,H.test.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (h7_lower H.dom₃.1) (h7_lower H.dom₄.1))
    (mul_pos (mul_pos H.pos₀ H.pos₁) H.pos₂).le

theorem Pass.positive (hk : 0 < k) (H : Pass k p) : 0 < h (p 3) + h (p 4) := by
  by_contra! h
  exact (hk.trans_le H.test).not_ge (mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (mul_pos H.pos₀ H.pos₁) H.pos₂).le h)

theorem convex_pass (hk : 0 < k) : Convex ℝ {p | Pass k p} := by
  intro p P q Q a b ha hb hs
  change Pass k p at P
  change Pass k q at Q
  have h₀ := LogMix.mk_of_le ha hb hs P.pos₀ Q.pos₀ le_rfl
  have h₁ := LogMix.mk_of_le ha hb hs P.pos₁ Q.pos₁ le_rfl
  have h₂ := LogMix.mk_of_le ha hb hs P.pos₂ Q.pos₂ le_rfl
  have h₃ := LogMix.poisson ha hb hs P.cap₃ Q.cap₃ P.cap₄ Q.cap₄ (P.positive hk) (Q.positive hk)
  have affine {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) : a*x+b*y ≤ 1 := by
    linarith only [hs,mul_le_of_le_one_right ha hx,mul_le_of_le_one_right hb hy]
  exact ⟨h₀.pos,h₁.pos,h₂.pos,affine P.cap₃ Q.cap₃,affine P.cap₄ Q.cap₄,
    (((h₀.mul h₁).mul h₂).mul h₃).propagate ha hb hs hk P.test Q.test⟩

end Vertex
end Reservations.Exterior.Proposals.Small.Survivor
end

/-!
# Rational arithmetic for a finite list of §8 vertices
Each record contains all five affine expressions at one vertex.
Both endpoint comparisons and the exact degree-seven polynomial are
evaluated over rationals. The numerical pass theorem reaches any
point in the convex hull of the checked records.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Vertex
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

structure Record where
  tree : ℚ
  margin : ℚ
  multiplier : ℚ
  m : ℚ
  M : ℚ

namespace Record

def approx (z : ℚ) := z * (1-z+z^2/2-z^3/6+z^4/24-z^5/120+z^6/720-z^7/5040)

theorem approx_cast (z : ℚ) : (approx z:ℝ) = h7 z := by
  unfold approx h7 exp7
  push_cast
  rfl

def toPoint (r : Record) : Point := ![r.tree,r.margin,r.multiplier,r.m,r.M]

def check (k : ℚ) (r : Record) : Bool :=
  decide (0 < r.tree ∧ 0 < r.margin ∧ 0 < r.multiplier ∧
    0 ≤ r.m ∧ r.m ≤ 1 ∧ 0 ≤ r.M ∧ r.M ≤ 1 ∧
    k ≤ r.tree*r.margin*r.multiplier*(approx r.m + approx r.M))

theorem sound (k : ℚ) (r : Record) (h : check k r = true) :
    RationalTest k r.toPoint := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true h
  refine ⟨Rat.cast_pos.mpr h₀,Rat.cast_pos.mpr h₁,Rat.cast_pos.mpr h₂,
    ⟨Rat.cast_nonneg.mpr h₃,?_⟩,⟨Rat.cast_nonneg.mpr h₅,?_⟩,?_⟩
  · change (r.m:ℝ) ≤ 1
    exact_mod_cast h₄
  · change (r.M:ℝ) ≤ 1
    exact_mod_cast h₆
  have H := (Rat.cast_le (K:=ℝ)).mpr h₇
  push_cast at H
  rw [approx_cast,approx_cast] at H
  exact H

end Record
end Reservations.Exterior.Proposals.Small.Survivor.Vertex
end

noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
def weight (m : ℝ) : ℝ := if m < 0.15 then 0 else if m < 0.25 then 1/4 else 1/3
def retention : ℝ := 1 - 0.0091
def baseW (e a u l A : ℝ) := 1-u-e+a/2-A-l
def firstW (e a u l A lam : ℝ) := baseW e a u l A + lam*(l+(e+a)/2)
def secondW (e u b lam : ℝ) := u+(lam+b-1/2)*e
def prob (e a : ℝ) := 1-(e+a)/2
def margin1 (e a u A m : ℝ) := prob e a * firstW e a u (1.5*a) A (weight m)
def margin2 (e u m : ℝ) := prob e e * secondW e u (1/4) (weight m)
def factor (e u A m M R : ℝ) :=
  retention * (h m + h M) * R / (1-A/(u-e))
def factorI (e u T : ℝ) :=
  let m := u-T-e/2
  factor e u T m (1-u-e/2) (max (margin1 e e u T m) (margin2 e u m))
def factorY (e u T : ℝ) :=
  factor e u 0 u (max (u+e/2) (1-u-e-T)) (margin1 e (min e (1-2*u)) u 0 u)

end Reservations.Exterior.Proposals.Small.Survivor
end
