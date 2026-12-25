import Reservations.BernRegion

/-!
# Reducing the regional score to eight secants

The score is affine in the number of repairs from the eighth repair
onward. Its value at zero dominates the intercept of that tail. Thus
the steepest loss always occurs among repairs one through eight. The
single-repair term is handled with its own exact slope.
-/

noncomputable section
namespace Reservations.Exterior.Score
open TSPGap Finset Trials Trees
open scoped Classical

def slope (S : ℕ → ℝ) (j : ℕ) := (S 0 - S j)/(j:ℝ)

theorem slope_eq (S : ℕ → ℝ) {j : ℕ} (h : 1 ≤ j) :
    slope S j * (j:ℝ) = S 0 - S j :=
  div_mul_cancel₀ _ (by exact_mod_cast (show j ≠ 0 from by omega))

theorem steepest (S : ℕ → ℝ) (a b : ℝ) (hb : b ≤ S 0)
    (ht : ∀ j : ℕ, 8 ≤ j → S j = b - a*j) :
    ∃ j ∈ Icc (1:ℕ) 8, ∀ k : ℕ, 1 ≤ k → slope S k ≤ slope S j := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image (Icc (1:ℕ) 8) (slope S)
    ⟨1,mem_Icc.mpr ⟨le_rfl,by norm_num⟩⟩
  refine ⟨j,hj,fun k hk => ?_⟩
  rcases le_total k 8 with h|h
  · exact hmax k (mem_Icc.mpr ⟨hk,h⟩)
  refine le_trans ?_ (hmax 8 (mem_Icc.mpr ⟨by norm_num,le_rfl⟩))
  unfold slope
  rw [ht k h,ht 8 le_rfl,div_le_div_iff₀ (by exact_mod_cast (show 0 < k from hk)) (by norm_num)]
  push_cast
  have h8 : (8:ℝ) ≤ k := by exact_mod_cast h
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h8)]

def estimate (S : ℕ → ℝ) (m : ℝ) (j : ℕ) :=
  S 0 - m * ((1-line m)*slope S j + line m*slope S 1)

theorem secant {Ω : Type} [Fintype Ω] (q : Law Ω) (K : Ω → ℕ)
    (hk : IndependentSum q K) (S : ℕ → ℝ) (a b : ℝ) (hb : b ≤ S 0)
    (ht : ∀ j : ℕ, 8 ≤ j → S j = b-a*j) :
    ∃ j ∈ Icc (1:ℕ) 8, estimate S (q.avg (fun t => (K t:ℝ))) j ≤ q.avg (fun t => S (K t)) := by
  obtain ⟨j,hj,hmax⟩ := steepest S a b hb ht
  let m := q.avg (fun t => (K t:ℝ))
  let I := fun t => if K t = 1 then (1:ℝ) else 0
  have one : m*line m ≤ q.avg I := (hk.lower rfl).1
  have h1 : 0 ≤ slope S j - slope S 1 := sub_nonneg.mpr (hmax 1 le_rfl)
  have pt (t) : S 0 - slope S j * (K t:ℝ) + (slope S j-slope S 1)*I t ≤ S (K t) := by
    rcases Nat.eq_zero_or_pos (K t) with hz|hz
    · simp [I,hz]
    by_cases h : K t = 1
    · simp [I,h,slope]
    have hle := mul_le_mul_of_nonneg_right (hmax (K t) hz) (Nat.cast_nonneg (K t))
    rw [slope_eq S hz] at hle
    simp only [I,ite_eq_right h,mul_zero,add_zero]
    linarith only [hle]
  have hh := q.avg_mono pt
  rw [q.avg_add (fun t => S 0 - slope S j * (K t:ℝ)) (fun t => (slope S j-slope S 1)*I t),
    q.avg_smul _ I,q.avg_sub (fun _ => S 0) (fun t => slope S j*(K t:ℝ)),
    q.avg_smul _ (fun t => (K t:ℝ)),q.avg_const] at hh
  refine ⟨j,hj,?_⟩
  change estimate S m j ≤ _
  unfold estimate
  have hm := mul_le_mul_of_nonneg_left one h1
  unfold m at *
  linarith only [hh,hm]

def g (z : ℝ) := max 0 z - 0.31 * max 0 (-z)
def z9 (w ρ : ℝ) (j : ℕ) := 2 * max 0 (w - 2*ρ*j) / 9
def z7 (w ρ α U V : ℝ) (j : ℕ) :=
  (if j = 0 then U * α * max 0 (w - ρ/1000000) + V*w
   else U * g (2*w - 4*ρ*j) + (V-U)*α * max 0 (w-4*ρ*j-ρ/1000000)) / 7

def score (w ρ α U V δ ψ : ℝ) (j : ℕ) :=
  3/4 * ((1-δ)*ψ*z9 w ρ j + δ*z7 w ρ α U V j)

def tailSlope (ρ U δ : ℝ) := 3/4 * δ*U*0.31*4*ρ/7
def intercept (w U δ : ℝ) := 3/4 * δ*U*0.31*2*w/7

theorem score_tail (w ρ α U V δ ψ : ℝ) (hw : w ≤ 1) (hr : 1/16 ≤ ρ)
    (j : ℕ) (hj : 8 ≤ j) :
    score w ρ α U V δ ψ j = intercept w U δ - tailSlope ρ U δ * j := by
  have hj' : (8:ℝ) ≤ j := by exact_mod_cast hj
  have h : 1 ≤ 2*ρ*j := by
    nlinarith only [hr,hj',mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hj')]
  have hz : j ≠ 0 := by omega
  simp only [score,z9,z7,ite_eq_right hz,g,tailSlope,intercept,
    max_eq_left (show w-2*ρ*j ≤ 0 by linarith),
    max_eq_left (show 2*w-4*ρ*j ≤ 0 by linarith),
    max_eq_right (show 0 ≤ -(2*w-4*ρ*j) by linarith),
    max_eq_left (show w-4*ρ*j-ρ/1000000 ≤ 0 by linarith)]
  ring

theorem intercept_le (w ρ α U V δ ψ : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ α)
    (hu : 0 ≤ U) (hv : U ≤ V) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hp : 0 ≤ ψ) :
    intercept w U δ ≤ score w ρ α U V δ ψ 0 := by
  have h1 : 0 ≤ (1-δ)*ψ*z9 w ρ 0 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hd') hp)
      (div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (by norm_num))
  have h2 : U * w ≤ U * α * max 0 (w-ρ/1000000) + V*w :=
    (mul_le_mul_of_nonneg_right hv hw).trans
      (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hu ha) (le_max_left _ _)))
  unfold score intercept
  simp only [z7,ite_true]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hd,mul_nonneg hd (mul_nonneg hu hw)]

theorem regional_secant {n : ℕ} {x : Vec (n+1)}
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ) (P A : Finset (Fin n))
    (ho : (P \ A).Nonempty) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (w ρ α U V δ ψ : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) (hr : 1/16 ≤ ρ) (ha : 0 ≤ α)
    (hu : 0 ≤ U) (hv : U ≤ V) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hψ : 0 ≤ ψ) :
    ∃ j ∈ Icc (1:ℕ) 8, estimate (score w ρ α U V δ ψ) (repairs μ P A) j ≤
      (onRegion μ P hp).avg (fun T => score w ρ α U V δ ψ (Exchange.deficit T.val (P \ A))) := by
  obtain ⟨hk,hm⟩ := Conditioned.repairs_law P μ hμ A ho hp
  rw [← hm]
  exact secant _ _ hk _ _ _ (intercept_le w ρ α U V δ ψ hw ha hu hv hd hd' hψ)
    (score_tail w ρ α U V δ ψ hw' hr)

end Reservations.Exterior.Score
