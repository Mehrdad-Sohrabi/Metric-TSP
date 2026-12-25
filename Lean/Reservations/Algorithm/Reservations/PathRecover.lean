import Reservations.PathTriangle

/-!
# Recovering the triangle term
The data are the original local prices and the incidence of a middle
and a same-direction outer witness with each triangle. No packing or
choice of vertices is part of the input.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open Finset Classical
set_option maxHeartbeats 1800000

abbrev ρ : ℝ := Column.rho
abbrev μ : ℝ := Column.mu
abbrev ζ : ℝ := Column.zeta
abbrev α : ℝ := Price.α
abbrev β : ℝ := Price.β
abbrev δ : ℝ := Price.δ
abbrev τ : ℝ := Price.τ₁
abbrev η : ℝ := Price.η
abbrev fh : ℝ := Column.fH
abbrev A₀ : ℝ := 1+α

theorem beta_nn : 0 ≤ β :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Price.β)
theorem delta_nn : 0 ≤ δ :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Price.δ)
theorem delta_le : δ ≤ β :=
  by exact_mod_cast (by decide +kernel : Price.δ ≤ Price.β)
theorem beta_le : β ≤ τ :=
  by exact_mod_cast (by decide +kernel : Price.β ≤ Price.τ₁)
theorem tau_eq : β + δ = τ :=
  by exact_mod_cast (by decide +kernel : Price.β + Price.δ = Price.τ₁)
theorem tau_nn : 0 ≤ τ := beta_nn.trans beta_le
theorem rho_nn : 0 ≤ ρ :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.rho)
theorem a_ge : 1 ≤ A₀ :=
  by unfold A₀ α; exact_mod_cast (by decide +kernel : (1:ℚ) ≤ 1+Price.α)
theorem fh_lt : fh < 1 :=
  by exact_mod_cast (by decide +kernel : Column.fH < (1:ℚ))

def bonus (w b : ℝ) := (1-w)*b
def test (w a b : ℝ) := (1+a)*w + bonus w b
def unitH (π p : ℝ) := β*π+δ*|π-p|

/-- Price and incidence data on a single noncrossing component. The
second soft edge, if present, has the same capped connection price;
otherwise the outer soft edge has connection price zero. -/
structure Geometry (P : Problem) where
  w : P.Vertex → ℝ
  pre : P.Vertex → ℝ
  post : P.Vertex → ℝ
  gain : P.Vertex → ℝ
  owner : P.Soft → P.Vertex
  mass : P.Soft → ℝ
  price : P.Soft → ℝ
  connection : P.Soft → ℝ
  middle : P.Tri → P.Vertex
  same : P.Tri → P.Vertex
  weight : ∀ i, P.weight i.val = test (w i) (post i) (gain i)
  w_range : ∀ i, 0 ≤ w i ∧ w i ≤ fh
  pre_range : ∀ i, 0 ≤ pre i ∧ pre i ≤ ρ
  post_range : ∀ i, 0 ≤ post i ∧ post i ≤ ρ
  gain_range : ∀ i, 0 ≤ gain i ∧ gain i ≤ ρ
  distinct : Function.Injective owner
  price_range : ∀ e, 0 ≤ price e ∧ price e ≤ ρ
  connection_range : ∀ e, 0 ≤ connection e ∧ connection e ≤ ρ
  penalty : ∀ e, P.penalty e.val.1 e.val.2 ≤ μ*mass e +
    (if price e ≤ ρ-gain (owner e) then bonus (w (owner e)) (gain (owner e)) else 0)
  usedM : ∀ t, P.uses t (.inl (middle t))
  usedS : ∀ t, P.uses t (.inl (same t))
  apart : ∀ t, middle t ≠ same t
  shared : ∀ t, pre (middle t) = post (same t)
  outer : ∀ t, ∃ e, P.uses t (.inr e) ∧ post (same t)-gain (same t) ≤ price e ∧
    (connection e = 0 ∨ ∃ e', P.uses t (.inr e') ∧ e ≠ e' ∧ connection e' = connection e)

namespace Geometry
variable {P : Problem} (g : Geometry P)

def H (e : P.Soft) := unitH (g.price e) (g.connection e)
def E (i : P.Vertex) := bonus (g.w i) (g.gain i)
def charge (i : P.Vertex) := (τ*ρ-β*g.gain i) * g.E i
def covered (e : P.Soft) := μ*g.mass e*g.H e
def reserve (i : P.Vertex) :=
  (if ∃ t, g.middle t = i then A₀ else 1)*g.w i*(ρ-g.pre i)

theorem H_nn (e) : 0 ≤ g.H e :=
  add_nonneg (mul_nonneg beta_nn (g.price_range e).1) (mul_nonneg delta_nn (abs_nonneg _))

theorem E_nn (i) : 0 ≤ g.E i :=
  mul_nonneg (sub_nonneg.mpr ((g.w_range i).2.trans fh_lt.le)) (g.gain_range i).1

theorem charge_nn (i) : 0 ≤ g.charge i :=
  mul_nonneg (sub_nonneg.mpr (mul_le_mul beta_le (g.gain_range i).2 (g.gain_range i).1 tau_nn))
    (g.E_nn i)

theorem soft_cover (e : P.Soft) :
    P.penalty e.val.1 e.val.2 * g.H e ≤ g.covered e + g.charge (g.owner e) := by
  have hc := mul_le_mul_of_nonneg_right (g.penalty e) (g.H_nn e)
  unfold covered
  refine hc.trans ?_
  rw [add_mul]
  refine add_le_add (le_refl _) ?_
  split
  · rename_i h
    have hgap : |g.price e-g.connection e| ≤ ρ :=
      abs_le.mpr (by constructor <;> linarith [(g.price_range e),(g.connection_range e)])
    have h₁ := mul_le_mul_of_nonneg_left h beta_nn
    have h₂ := mul_le_mul_of_nonneg_left hgap delta_nn
    have hh : g.H e ≤ τ*ρ-β*g.gain (g.owner e) := by
      unfold H unitH
      rw [← tau_eq]
      linarith only [h₁,h₂]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hh (g.E_nn _)
  · rw [zero_mul]
    exact g.charge_nn _

theorem triangle_cover (t : P.Tri) :
    τ*(g.post (g.same t) - g.gain (g.same t)) ≤
    ∑ e : P.Soft, if P.uses t (.inr e) then g.H e else 0 := by
  obtain ⟨e,he,hcost,h⟩ := g.outer t
  refine le_trans (mul_le_mul_of_nonneg_left hcost tau_nn) ?_
  let f (a : P.Soft) := if P.uses t (.inr a) then g.H a else 0
  have hn (e : P.Soft) : 0 ≤ f e := by
    unfold f
    split
    · exact g.H_nn _
    · exact le_rfl
  rcases h with h|⟨e',he',hne,h⟩
  · refine le_trans ?_ (single_le_sum (fun e _ => hn e) (mem_univ e))
    unfold f
    rw [ite_eq_left he,H,unitH,h,sub_zero,abs_of_nonneg (g.price_range e).1,← tau_eq,add_mul]
  have hh : (∑ a ∈ ({e,e'} : Finset P.Soft), f a) ≤ ∑ a, f a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => hn a)
  rw [sum_pair hne] at hh
  refine le_trans ?_ hh
  unfold f
  rw [ite_eq_left he,ite_eq_left he',H,H,unitH,unitH,h,← tau_eq]
  exact Triangle.chord_pair delta_nn delta_le (g.price_range _).1

theorem aggregate {p : P.Tri → ℝ} (hp : Packing.Feasible P.uses P.cap p) :
    (∑ i, τ*role p g.same i*(g.post i-g.gain i)) ≤
      (∑ e, g.covered e) + ∑ i, g.charge i := by
  have ht (t : P.Tri) := mul_le_mul_of_nonneg_left (g.triangle_cover t) (hp.1 t)
  have hh := sum_le_sum (s := univ) (fun t _ => ht t)
  have hr :
      (∑ i, τ*role p g.same i*(g.post i-g.gain i)) =
      ∑ t, p t * (τ*(g.post (g.same t)-g.gain (g.same t))) := by
    rw [← role_formula p g.same (fun i => τ*(g.post i-g.gain i))]
    exact sum_congr rfl fun i _ => by ring
  rw [hr]
  refine hh.trans ?_
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ)]
  have ht' (e : P.Soft) :
      (∑ t, p t * (if P.uses t (.inr e) then g.H e else 0)) ≤
        g.covered e + g.charge (g.owner e) := by
    have he : (∑ t, p t * (if P.uses t (.inr e) then g.H e else 0)) =
        amount p (.inr e) * g.H e := by
      rw [amount,sum_mul]
      refine sum_congr rfl fun t _ => ?_
      split <;> simp
    rw [he]
    exact (mul_le_mul_of_nonneg_right (hp.2 (.inr e)) (g.H_nn e)).trans (g.soft_cover e)
  have h := sum_le_sum (s := univ) (fun e _ => ht' e)
  rw [sum_add_distrib] at h
  refine h.trans (add_le_add (le_refl _) ?_)
  rw [← sum_image g.distinct.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => g.charge_nn i)

end Geometry
end Reservations.Paths.Polygon.Problem
