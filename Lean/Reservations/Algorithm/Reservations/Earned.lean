import Reservations.Premium

/-!
# The secant estimate after paying for the alternative draw
-/
noncomputable section
namespace Reservations.Exterior.Score
open Finset TSPGap Trees
set_option maxHeartbeats 800000

/-- The four scalar comparisons required at the two initial tails. -/
structure Tails (U V c H J ψ : ℝ) : Prop where
  lower : U ≤ H
  upper : H ≤ ψ
  fallback : V - c * (H-U) ≤ J
  ratio : U ≤ V ∧ V ≤ 2*U

def earned (A B H J : ℝ) := (A-B)*H + B*J

theorem combine {A B H J ψ U V c Δ w ρ X : ℝ}
    (ht : Tails U V c H J ψ) (hb : 0 ≤ B ∧ B ≤ w+ρ)
    (hΔ : 0 ≤ Δ) (hgap : (c-Δ)*B ≤ A-B)
    (hpaid : X - U * Δ*(w+ρ) ≤ (A-B)*U+B*V) :
    X ≤ earned A B H J + Δ*(w+ρ)*ψ := by
  have h1 := mul_le_mul_of_nonneg_right hgap (sub_nonneg.mpr ht.lower)
  have h2 := mul_le_mul_of_nonneg_left ht.fallback hb.1
  have h3 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr ht.lower)) hΔ
  have h4 := mul_le_mul_of_nonneg_left ht.upper (mul_nonneg hΔ (hb.1.trans hb.2))
  unfold earned
  linarith only [hpaid,h1,h2,h3,h4]

variable {E : Type} [Fintype E] {ρ : ℝ} (d : Draw E ρ)

def score7 (w σ H J : ℝ) (I k : ℕ) := earned (d.A w σ I k) (d.B w σ I k) H J

theorem recovery {w σ H J ψ U V c α lam Δ : ℝ} (I k : ℕ)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hr : 0 ≤ ρ) (he : ρ/1000000 ≤ w)
    (hs : 0 ≤ σ) (hs' : I = 1 → σ ≤ ρ) (hi : I = 1 → k = 0)
    (hu : 0 ≤ U) (ht : Tails U V c H J ψ)
    (hα : α ≤ 1) (hl : lam ≤ 0.62) (hla : lam ≤ α)
    (hΔ : 0 ≤ Δ) (hm : α ≤ d.mass+Δ)
    (hc : c ≤ 1) (hc' : c ≤ 0 ∨ (ρ ≤ w ∧ c*w ≤ α*(w-ρ))) :
    7*z7 w ρ α U V k + U*(lam*σ - d.expense) ≤
      score7 d w σ H J I k + Δ*(w+ρ)*ψ := by
  apply combine ht (d.B_bounds I k hw hw1 hr hs hs') hΔ (d.gap I k hw hw1 hr hs hΔ hm hc hc')
  linarith only [d.paid I k hw hr he hs hs' hi hu ht.ratio.1 ht.ratio.2 hα hl hla hΔ hm]

/-- Rounded premiums on actual internal labels cover the alternate
    expense. The increase in conditional marginals comes from the graph. -/
theorem expense_bound {n : ℕ} {x : Vec (n+1)} (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (P : Finset (Fin n)) (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (f : E → Edge n) (fin : ∀ i, f i ∈ internalEdges P)
    (σ : Sample n → ℝ) (hs : ∀ T, InducesTreeOn P T.val →
      (∑ i, d.a i * Count.present (f i) T) ≤ σ T)
    {lam : ℝ} (hl : 0 ≤ lam) (hd : ∀ i, d.p i ≤ lam * edgeMean ν (f i)) :
    d.expense ≤ lam * (onRegion ν P hp).avg σ := by
  let q := onRegion ν P hp
  have hm (i : E) : d.p i * d.a i ≤ lam * q.avg (fun T => d.a i * Count.present (f i) T) := by
    have hh : q.avg (Count.present (f i)) = conditionalEdge ν P (f i) :=
      onRegion_event ν P hp (fun T => f i ∈ T)
    rw [q.avg_smul _ (Count.present (f i)),hh]
    have hv := (conditional_shift hx ν hν P hP hp).1 (f i) (fin i)
    linarith only [mul_le_mul_of_nonneg_right
      ((hd i).trans (mul_le_mul_of_nonneg_left hv hl)) (d.rounded i)]
  refine (sum_le_sum (fun i _ => hm i)).trans ?_
  rw [← mul_sum,← q.avg_sum univ (fun i T => d.a i * Count.present (f i) T)]
  apply mul_le_mul_of_nonneg_left _ hl
  apply sum_le_sum
  intro T _
  by_cases h : InducesTreeOn P T.val
  · exact mul_le_mul_of_nonneg_left (hs T h) (q.nonneg T)
  · simp [q,onRegion,h]

def benchmark {Ω : Type} [Fintype Ω] (q : Law Ω) (w ρ δ bar ψ Δ : ℝ)
    (k : Ω → ℕ) (D : Ω → ℝ) :=
  (1-δ)*bar*q.avg (fun t => z9 w ρ (k t)) + δ/7*(q.avg D + Δ*(w+ρ)*ψ)

/-- After recovering the alternate premium on average, one of the eight
    secants is a lower bound for the benchmark at the child. -/
theorem earned_secant {Ω : Type} [Fintype Ω] (q : Law Ω) (k : Ω → ℕ)
    (hk : Trials.IndependentSum q k) (σ : Ω → ℝ) (D : Ω → ℝ)
    {w α U V δ bar ψ Δ lam : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hr : 1/16 ≤ ρ) (ha : 0 ≤ α) (hu : 0 ≤ U) (hv : U ≤ V)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hbar : 0 ≤ bar)
    (hpay : d.expense ≤ lam * q.avg σ)
    (h : ∀ t, q.mass t ≠ 0 → 7*z7 w ρ α U V (k t) + U*(lam*σ t - d.expense) ≤
      D t + Δ*(w+ρ)*ψ) :
    ∃ j ∈ Icc (1:ℕ) 8, estimate (score w ρ α U V δ bar) (q.avg (fun t => (k t:ℝ))) j ≤
      3/4 * benchmark q w ρ δ bar ψ Δ k D := by
  let X := fun t => z7 w ρ α U V (k t)
  let Y := fun t => z9 w ρ (k t)
  have hm : q.avg (fun t => 7*X t + U*(lam*σ t - d.expense)) ≤
      q.avg (fun t => D t + Δ*(w+ρ)*ψ) := by
    apply sum_le_sum
    intro t _
    by_cases ht : q.mass t = 0
    · simp [ht]
    exact mul_le_mul_of_nonneg_left (h t ht) (q.nonneg t)
  rw [q.avg_add (fun t => 7*X t) (fun t => U*(lam*σ t - d.expense)),
    q.avg_smul _ X,q.avg_smul _ (fun t => lam*σ t - d.expense),
    q.avg_sub (fun t => lam*σ t) (fun _ => d.expense),q.avg_smul _ σ,q.avg_const,
    q.avg_add D (fun _ => Δ*(w+ρ)*ψ),q.avg_const] at hm
  obtain ⟨j,hj,hj'⟩ := secant q k hk _ _ _
    (intercept_le w ρ α U V δ bar hw ha hu hv hd hd' hbar)
    (score_tail w ρ α U V δ bar hw' hr)
  refine ⟨j,hj,hj'.trans ?_⟩
  unfold score benchmark
  rw [q.avg_smul _ (fun t => (1-δ)*bar*Y t + δ*X t),
    q.avg_add (fun t => (1-δ)*bar*Y t) (fun t => δ*X t),q.avg_smul _ X,q.avg_smul _ Y]
  change 3/4*((1-δ)*bar*q.avg Y + δ*q.avg X) ≤
    3/4*((1-δ)*bar*q.avg Y + δ/7*(q.avg D + Δ*(w+ρ)*ψ))
  linarith only [mul_le_mul_of_nonneg_left hm hd,mul_nonneg hd (mul_nonneg hu (sub_nonneg.mpr hpay))]

end Reservations.Exterior.Score
