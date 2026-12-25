import Reservations.SpectralFirst

/-!
# The three-exit layer from a three-trial conditional law (Draft lines 1258–1264)

"Given `N = s`, write `ν_i = E[N_i | N = s]`. The child count is a sum in law of `s`
independent Bernoulli trials. ... The triple probability in `i` is at most
`ν_i E[N_i(N_i−1) | N=3]/18` by arithmetic–geometric mean on the three parameters and their
pair products."

`triple_input` turns two facts about the layer `N = 3` into the `triple` input of
`Single.endpoint_hit`: (i) the child count on that layer is a three-trial Bernoulli sum, stated
without division as a generating-function identity
`E[1{N=3} t^{N_i}] = π (1−x+xt)(1−y+yt)(1−z+zt)` for all real `t`, and (ii) the bound
`x + y + z ≤ three(M, a_i)` on the conditional mean (the draft's prefix-coupling bound).
A layer of probability zero (`π = 0`) is allowed.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset

variable {Ω : Type} [Fintype Ω]

/-- **The `triple` input of `Single.endpoint_hit`** from a three-trial law on the layer `N = 3`
whose mean is at most `three(M, a_i)`. -/
theorem triple_input {I : Type} (q : Law Ω) (N : Ω → I → ℕ) (n : Ω → ℕ) (M : ℝ) (a : I → ℝ)
    (i : I) (x y z π : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hv : x + y + z ≤ Single.three M (a i))
    (hgen : ∀ t : ℝ, q.avg (fun w => if n w = 3 then t ^ N w i else 0) =
      π * ((1 - x + x * t) * (1 - y + y * t) * (1 - z + z * t))) :
    q.avg (fun w => Single.tripleError (N w) M a i (n w)) ≤ 0 := by
  -- the layer mass
  have hπ : 0 ≤ π := by
    have h1 := hgen 1
    simp only [one_pow, mul_one, sub_add_cancel] at h1
    have h0 : 0 ≤ q.avg (fun w => if n w = 3 then (1:ℝ) else 0) :=
      sum_nonneg fun w _ => mul_nonneg (q.nonneg w) (by dsimp only; split <;> norm_num)
    linarith
  -- coefficients of the three-trial law
  let c : ℕ → ℝ := fun k => if k = 0 then (1 - x) * (1 - y) * (1 - z)
    else if k = 1 then x * (1 - y) * (1 - z) + (1 - x) * y * (1 - z) + (1 - x) * (1 - y) * z
    else if k = 2 then x * y * (1 - z) + x * (1 - y) * z + (1 - x) * y * z
    else x * y * z
  have hmatch : ∀ f : ℕ → ℝ, ∑ w ∈ (univ : Finset Ω),
      (q.mass w * (if n w = 3 then (1:ℝ) else 0)) * f (N w i) =
      ∑ k ∈ range 4, (π * c k) * f k := by
    apply sum_eq_of_gen
    intro t
    have e : ∑ w ∈ (univ : Finset Ω), q.mass w * (if n w = 3 then (1:ℝ) else 0) * t ^ N w i =
        q.avg (fun w => if n w = 3 then t ^ N w i else 0) := by
      unfold Law.avg
      exact sum_congr rfl fun w _ => by by_cases hn : n w = 3 <;> simp [hn]
    rw [e, hgen t]
    simp only [sum_range_succ, sum_range_zero, c]
    norm_num
    ring
  have hval : q.avg (fun w => Single.tripleError (N w) M a i (n w)) =
      ∑ w ∈ (univ : Finset Ω), (q.mass w * (if n w = 3 then (1:ℝ) else 0)) *
        ((if N w i = 3 then (1:ℝ) else 0) - Single.three M (a i) / 18 *
          (Single.ordered (N w i) : ℝ)) := by
    unfold Law.avg Single.tripleError Single.triples
    refine sum_congr rfl fun w _ => ?_
    by_cases hn : n w = 3 <;> simp [hn]
  rw [hval, hmatch (fun k => (if k = 3 then (1:ℝ) else 0) - Single.three M (a i) / 18 *
    (Single.ordered k : ℝ))]
  simp only [sum_range_succ, sum_range_zero, c]
  norm_num [Single.ordered]
  have ht := Single.triple_moment hx hy hz hv
  nlinarith [mul_le_mul_of_nonneg_left ht hπ]

end Reservations.Exterior.Spectral
