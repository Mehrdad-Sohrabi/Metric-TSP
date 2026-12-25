import Reservations.CertDistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The reciprocal trial-count continuation

For σ = 1/n this continuation reproduces the binomial law through
count four. At σ = 0 it is the Poisson law. The remaining probability
is assigned to count five in both cases.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 4800

def continuation (s : ℕ) (σ : ℝ) (j : ℕ) : ℝ :=
  let u := (s:ℝ)/100
  if σ = 0 then poiPoint s j
  else (∏ i ∈ range j, (1-(i:ℝ)*σ)) * u^j * (1-u*σ)^(σ⁻¹-(j:ℝ)) / (j.factorial:ℝ)

theorem product_falling {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j ≤ n) :
    (∏ i ∈ range j, (1-(i:ℝ)*(1/(n:ℝ)))) = (n.descFactorial j:ℝ)/(n:ℝ)^j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  induction j with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ,ih (by omega),Nat.descFactorial_succ,Nat.cast_mul,
      Nat.cast_sub (by omega : i ≤ n),pow_succ]
    field_simp

theorem continuation_eq {n : ℕ} (hn : 65 ≤ n) (s j : ℕ) (hj : j ≤ 4) :
    continuation s (1/n) j = binPoint n s j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : (1:ℝ)/n ≠ 0 := by positivity
  have hf : (0:ℝ) < j.factorial := by positivity
  have he : ((1:ℝ)/n)⁻¹ - (j:ℝ) = ((n-j:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : j ≤ n),one_div,inv_inv]
  have hy : (s:ℝ)/100 * (1/n) = (s:ℝ)/(100*n) := by field_simp
  simp only [continuation,ite_eq_right hs,he,hy,Real.rpow_natCast,
    product_falling (by omega : 0 < n) (by omega : j ≤ n),
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,binPoint,div_pow,mul_pow]
  field_simp

theorem capped_congr {f g : ℕ → ℝ} (h : ∀ j, j ≤ 4 → f j = g j) (k : ℕ) :
    capped k f = capped k g := by
  funext y
  unfold capped
  have hv (j : ℕ) (hj : j ∈ range (5-k)) : f j = g j :=
    h j (by have := mem_range.mp hj; omega)
  rw [sum_congr rfl hv]
  congr 1
  exact sum_congr rfl (fun j hj => by rw [hv j hj])

theorem continuation_node {n : ℕ} (hn : n = 0 ∨ 65 ≤ n) (k s : ℕ) :
    capped k (continuation s (1/n)) = nodeLaw k n s := by
  rcases hn with rfl|hn
  · apply capped_congr
    intro j _
    simp [continuation,meshPoint]
  · cases n with
    | zero => omega
    | succ n => exact capped_congr (continuation_eq hn s) k

end Reservations.Exterior.CertKernel
