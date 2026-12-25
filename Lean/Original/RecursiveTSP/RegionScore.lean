import RecursiveTSP.Coins
import RecursiveTSP.Budget

/-!
# Exterior proposal scores in Section 4

The inputs describe the conditional law given connectivity in the tested
region. The sole-success estimate from the Bernoulli spectrum is rational.
It suffices for all three ranges of exterior mass. The Cauchy estimate below
is applied pointwise as a square, so zero means need no separate convention.
-/
noncomputable section
namespace RecursiveTSP.RegionScore
open Finset

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {e : ℝ} {N : Ω → ℕ}

def avg (w f : Ω → ℝ) : ℝ := ∑ o, w o * f o

def hit (k : ℕ) : ℝ := if k = 1 then 1 else 0

def score (b : ℝ) (k : ℕ) := max ((1-b)/8 - 0.0046*((k:ℝ)-1)/2) 0

/-- A candidate at a tested region. The spectrum records the mean and
sole-success probability of a sum of Bernoullis. The last two conditions
are the negative covariance of disjoint exterior counts and the
independence of the two factors in (10), respectively. -/
structure Candidate (w : Ω → ℝ) (N : Ω → ℕ) (e : ℝ) where
  b : ℝ
  ξ : ℝ
  inside : Ω → ℕ
  outside : Ω → ℕ
  low : 0 ≤ b
  high : b ≤ 0.8
  loss : 0 ≤ ξ
  upper : ∀ o, outside o ≤ N o
  internal : avg w (fun o => (inside o : ℝ)) ≤ 2 + 0.2 - b + e/2
  external : avg w (fun o => (outside o : ℝ)) = b - ξ
  spectrum : ∃ (m : ℕ) (p : Fin m → ℝ), (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
    (∑ i, p i) = b - ξ ∧ Exterior.sole univ p p = avg w (fun o => hit (outside o))
  negative : avg w (fun o => (outside o : ℝ) * ((N o : ℝ) - outside o)) ≤
    avg w (fun o => (outside o : ℝ)) * avg w (fun o => (N o : ℝ) - outside o)
  independent : avg w (fun o => score b (inside o) * (hit (outside o) / N o)) =
    avg w (fun o => score b (inside o)) * avg w (fun o => hit (outside o) / N o)

/-- The numerical estimate on each interval. All constants are exact. -/
theorem thresholds {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 0.8) :
    ∃ t : ℝ, 0 ≤ t ∧ (2+b)*t ≤ 2-b ∧
      8 * min b 0.013 ≤ 9*b*(0.9448-b)*t^2 := by
  by_cases h : b ≤ 0.018
  · refine ⟨0.982, by norm_num, by linarith, ?_⟩
    linarith only [min_le_left b (0.013:ℝ), mul_nonneg hb (sub_nonneg.mpr h), hb]
  by_cases h' : b ≤ 0.1
  · refine ⟨0.904, by norm_num, by linarith, ?_⟩
    have hp := mul_nonneg (show 0 ≤ b-0.018 by linarith) (sub_nonneg.mpr h')
    linarith only [min_le_right b (0.013:ℝ), hp, h]
  refine ⟨0.428, by norm_num, by linarith, ?_⟩
  have hp := mul_nonneg (show 0 ≤ b-0.1 by linarith) (sub_nonneg.mpr hu)
  linarith only [min_le_right b (0.013:ℝ), hp, h']

/-- The price cap loses at most ξ when the exterior mean drops by ξ. -/
private theorem loss_bound {b ξ t : ℝ}
    (hb : 0 ≤ b - ξ) (hξ : 0 ≤ ξ)
    (h : 8 * min b 0.013 ≤ 9*b*(0.9448-b)*t^2) :
    8 * (min b 0.013 - ξ) ≤ 9*(b-ξ)*(0.9448-b)*t^2 := by
  rcases le_total 8 (9*(0.9448-b)*t^2) with ha | ha
  · linarith only [mul_le_mul_of_nonneg_right ha hb, min_le_left b (0.013:ℝ)]
  · linarith only [h, mul_le_mul_of_nonneg_right ha hξ]

private theorem avg_mono (hw : ∀ o, 0 ≤ w o) {f g : Ω → ℝ}
    (h : ∀ o, f o ≤ g o) : avg w f ≤ avg w g :=
  sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h o) (hw o)

private theorem avg_add (w f g : Ω → ℝ) :
    avg w (fun o => f o + g o) = avg w f + avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

private theorem avg_mul (w : Ω → ℝ) (a : ℝ) (f : Ω → ℝ) :
    avg w (fun o => a * f o) = a * avg w f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The square-form Cauchy inequality, including the event N = 0. -/
private theorem pointwise_square (K t : ℝ) {k n : ℕ} (hk : k ≤ n) :
    2*t*K * hit k ≤ K^2 * (hit k / n) + t^2 * (hit k * n) := by
  by_cases h : k = 1
  · subst k
    have hn : 0 < (n : ℝ) := by exact_mod_cast hk
    simp only [hit, ite_true, mul_one, one_mul]
    apply le_of_mul_le_mul_right _ hn
    rw [add_mul, mul_assoc (K^2), div_mul_cancel₀ _ hn.ne']
    linarith only [sq_nonneg (K - t*n)]
  · simp [hit, h]

namespace Candidate

variable (a : Candidate w N e)

def credit (o : Ω) := score a.b (a.inside o) * (hit (a.outside o) / N o)

theorem credit_nonneg (o : Ω) : 0 ≤ a.credit o := by
  have hY : 0 ≤ hit (a.outside o) := by unfold hit; split <;> norm_num
  exact mul_nonneg (le_max_right _ _) (div_nonneg hY (Nat.cast_nonneg _))

theorem mean_nonneg (hw : ∀ o, 0 ≤ w o) : 0 ≤ a.b - a.ξ := by
  rw [← a.external]
  exact sum_nonneg fun o _ => mul_nonneg (hw o) (Nat.cast_nonneg _)

theorem hit_lower (hw : ∀ o, 0 ≤ w o) {t : ℝ} (ht : 0 ≤ t)
    (ht' : (2+a.b)*t ≤ 2-a.b) :
    t * (a.b - a.ξ) ≤ avg w (fun o => hit (a.outside o)) := by
  obtain ⟨m,p,hp,hm,hone⟩ := a.spectrum
  have hsum : (∑ i, p i) ≤ 1 := by linarith [a.high, a.loss]
  have hs := (Exterior.sole_law (s := univ) (p := p) (fun i _ => hp i) hsum).2.2
  rw [hm,hone] at hs
  have hμ := a.mean_nonneg hw
  have hratio : (2+(a.b-a.ξ))*t ≤ 2-(a.b-a.ξ) := by
    linarith only [ht', a.loss, mul_nonneg a.loss ht]
  apply le_of_mul_le_mul_left _ (show 0 < 2+(a.b-a.ξ) by linarith)
  linarith only [hs, mul_le_mul_of_nonneg_right hratio hμ]

theorem hit_total (hw : ∀ o, 0 ≤ w o) (hN : avg w (fun o => (N o : ℝ)) ≤ 2+e) :
    avg w (fun o => hit (a.outside o) * N o) ≤ (3+e) * (a.b-a.ξ) := by
  have h : ∀ o, hit (a.outside o) * N o ≤ (a.outside o : ℝ) +
      (a.outside o : ℝ) * ((N o : ℝ) - a.outside o) := by
    intro o
    by_cases h1 : a.outside o = 1
    · simp [hit,h1]
    have hle : (a.outside o : ℝ) ≤ N o := by exact_mod_cast a.upper o
    simp only [hit, ite_eq_right h1, zero_mul]
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hle))
  have hm := avg_mono hw h
  rw [avg_add w (fun o => (a.outside o : ℝ)) (fun o =>
    (a.outside o : ℝ) * ((N o : ℝ) - a.outside o)), a.external] at hm
  have hrest : avg w (fun o => (N o : ℝ) - a.outside o) ≤ 2+e :=
    (avg_mono hw fun o => sub_le_self (N o : ℝ) (Nat.cast_nonneg (a.outside o))).trans hN
  have hneg := a.negative
  rw [a.external] at hneg
  linarith only [hm, hneg, mul_le_mul_of_nonneg_left hrest (a.mean_nonneg hw)]

theorem normalized_hit (hw : ∀ o, 0 ≤ w o) (he : 0 ≤ e)
    (hN : avg w (fun o => (N o : ℝ)) ≤ 2+e)
    {t : ℝ} (ht : 0 ≤ t) (ht' : (2+a.b)*t ≤ 2-a.b) :
    t^2 * (a.b-a.ξ) ≤ (3+e) * avg w (fun o => hit (a.outside o) / N o) := by
  let K := 3+e
  have hK : 0 < K := by unfold K; linarith
  have hsq := avg_mono hw fun o => pointwise_square K t (a.upper o)
  rw [avg_add w (fun o => K^2 * (hit (a.outside o) / N o))
    (fun o => t^2 * (hit (a.outside o) * N o)), avg_mul, avg_mul, avg_mul] at hsq
  apply le_of_mul_le_mul_left _ hK
  unfold K at *
  linarith only [hsq, mul_le_mul_of_nonneg_left (a.hit_lower hw ht ht')
    (show 0 ≤ 2*t*(3+e) by positivity),
    mul_le_mul_of_nonneg_left (a.hit_total hw hN) (sq_nonneg t)]

theorem score_lower (hw : ∀ o, 0 ≤ w o) (ht : (∑ o, w o) = 1) (he : e < 2) :
    (0.9448-a.b)/8 ≤ avg w (fun o => score a.b (a.inside o)) := by
  have h : ∀ o, ((1-a.b)/8 + 0.0046/2) + (-0.0046/2) * (a.inside o : ℝ)
      ≤ score a.b (a.inside o) := by
    intro o
    apply le_trans _ (le_max_left _ _)
    linarith
  have hm := avg_mono hw h
  rw [avg_add w (fun _ => (1-a.b)/8 + 0.0046/2)
    (fun o => (-0.0046/2) * (a.inside o : ℝ)), avg_mul] at hm
  have hc (z : ℝ) : avg w (fun _ => z) = z := by rw [avg, ← sum_mul, ht, one_mul]
  rw [hc] at hm
  linarith only [hm, a.internal, he, a.low]

theorem credit_lower (hw : ∀ o, 0 ≤ w o) (htot : (∑ o, w o) = 1)
    (he : 0 ≤ e) (he' : e < 2) (hN : avg w (fun o => (N o : ℝ)) ≤ 2+e) :
    min a.b 0.013 - a.ξ ≤ 9 * (3+e) * avg w a.credit := by
  obtain ⟨t,ht,ht',htest⟩ := thresholds a.low a.high
  have h₁ := a.normalized_hit hw he hN ht ht'
  have h₂ := a.score_lower hw htot he'
  have hn : 0 ≤ avg w (fun o => hit (a.outside o) / N o) :=
    sum_nonneg fun o _ => mul_nonneg (hw o)
      (div_nonneg (by unfold hit; split <;> norm_num) (Nat.cast_nonneg _))
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (show 0 ≤ 3+e by linarith) hn)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 0.9448 - a.b by linarith [a.high])
  unfold credit
  rw [a.independent]
  linarith only [h₃, h₄, loss_bound (a.mean_nonneg hw) a.loss htest]

end Candidate

variable {ι : Type*} [Fintype ι] (a : ι → Candidate w N e)

/-- Credit (10) on one connected sample, in units of the region price. -/
def credit (o : Ω) : ℝ := ∑ i, (a i).credit o

theorem credit_nonneg (o : Ω) : 0 ≤ credit a o :=
  sum_nonneg fun i _ => (a i).credit_nonneg o

/-- (10) never exceeds the largest available positive score. This also
covers samples where no candidate has a unique outside incidence. -/
theorem credit_le_best (o : Ω)
    (ht : (∑ i, (a i).outside o) ≤ N o)
    {best : ℝ} (hb : 0 ≤ best)
    (hmax : ∀ i, (a i).outside o = 1 → score (a i).b ((a i).inside o) ≤ best) :
    credit a o ≤ best := by
  have h (i : ι) : (a i).credit o ≤ best * (((a i).outside o : ℝ) / N o) := by
    unfold Candidate.credit
    by_cases hi : (a i).outside o = 1
    · have hi' := hmax i hi
      simp only [hi, hit, ite_true, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right hi' (by positivity)
    · simp only [hit, ite_eq_right hi, zero_div, mul_zero]
      positivity
  calc
    _ ≤ ∑ i, best * (((a i).outside o : ℝ) / N o) := sum_le_sum fun i _ => h i
    _ = best * ((∑ i, ((a i).outside o : ℝ)) / N o) := by rw [← mul_sum, ← sum_div]
    _ ≤ best * ((N o : ℝ) / N o) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast ht)
        (Nat.cast_nonneg _)) hb
    _ ≤ best := mul_le_of_le_one_right hb (div_self_le_one _)

/-- If the credit is positive, some candidate is available and pays at
least that credit. Choosing the largest score can only increase it. -/
theorem exists_proposal (o : Ω)
    (ht : (∑ i, (a i).outside o) ≤ N o) (hpos : 0 < credit a o) :
    ∃ i, (a i).outside o = 1 ∧ credit a o ≤ score (a i).b ((a i).inside o) := by
  classical
  let F := univ.filter fun i => (a i).outside o = 1
  have hf : F.Nonempty := by
    by_contra h
    have hle := credit_le_best a o ht (best := 0) le_rfl (fun i hi =>
      (h ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim)
    exact hpos.not_ge hle
  obtain ⟨i, hi, hm⟩ := F.exists_max_image (fun j => score (a j).b ((a j).inside o)) hf
  refine ⟨i, (mem_filter.mp hi).2, credit_le_best a o ht (le_max_right _ _) ?_⟩
  exact fun j hj => hm j (mem_filter.mpr ⟨mem_univ _, hj⟩)

/-- The capped exterior mass of this region. -/
def capped : ℝ := ∑ i, min (a i).b 0.013

theorem avg_credit (w : Ω → ℝ) (a : ι → Candidate w N e) :
    avg w (credit a) = ∑ i, avg w (a i).credit := by
  unfold avg credit
  simp_rw [mul_sum]
  rw [sum_comm]

/-- The tested-region lower bound used in the field "test" of Price.Merge.
Here p is the probability of the conditioning event, and q is normalized
by the region price. -/
theorem merge_test (hw : ∀ o, 0 ≤ w o) (htot : (∑ o, w o) = 1)
    (he : 0 ≤ e) (he' : e < 2) (hN : avg w (fun o => (N o : ℝ)) ≤ 2+e)
    (hloss : (∑ i, (a i).ξ) ≤ e/2)
    {p q : ℝ} (hp : 1-e/2 ≤ p) (hq : p * avg w (credit a) ≤ q) :
    (1-e/2) * (capped a-e/2) ≤ 9*(3+e)*q := by
  have hsum := sum_le_sum (s := univ) fun i _ => (a i).credit_lower hw htot he he' hN
  rw [sum_sub_distrib, ← mul_sum, ← avg_credit] at hsum
  have hA : capped a - e/2 ≤ 9 * (3+e) * avg w (credit a) := by
    unfold capped
    exact (sub_le_sub_left hloss _).trans hsum
  have hc : 0 ≤ avg w (credit a) := sum_nonneg fun o _ =>
    mul_nonneg (hw o) (credit_nonneg a o)
  have hq' := (mul_le_mul_of_nonneg_right hp hc).trans hq
  linarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ 1-e/2 by linarith),
    mul_le_mul_of_nonneg_left hq' (show 0 ≤ 9*(3+e) by positivity)]

/-- This is the pointwise estimate summed by the global exterior budget. -/
theorem merge_charge (hw : ∀ o, 0 ≤ w o) (htot : (∑ o, w o) = 1)
    (he : 0 ≤ e) (he' : e < 2) (hN : avg w (fun o => (N o : ℝ)) ≤ 2+e)
    (hloss : (∑ i, (a i).ξ) ≤ e/2) (hmass : (∑ i, (a i).b) ≤ 2+e)
    {p q : ℝ} (hp : 1-e/2 ≤ p) (hq : p * avg w (credit a) ≤ q) :
    capped a ≤ 32*q + Price.phi e := by
  have hc : 0 ≤ avg w (credit a) := sum_nonneg fun o _ =>
    mul_nonneg (hw o) (credit_nonneg a o)
  have hq0 := (mul_nonneg (show 0 ≤ p by linarith) hc).trans hq
  have hl : capped a ≤ ∑ i, (a i).b := sum_le_sum fun i _ => min_le_left _ _
  exact Price.exterior_charge hq0 (hl.trans hmass)
    (fun _ => merge_test a hw htot he he' hN hloss hp hq)

end RecursiveTSP.RegionScore
