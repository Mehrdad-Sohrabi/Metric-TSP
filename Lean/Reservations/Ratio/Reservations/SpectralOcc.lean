import Reservations.SpectralSecond

/-!
# The count law in the eigenbasis: trials, occupancy and the largest trial

With an orthogonal diagonalization `K_S = V diag(λ) Vᵀ` of the kernel on the designated exits:

* `det_conj_diag`: `det(1 + c V diag(λ) Vᵀ) = ∏ (1 + c λ_j)`.
* `count_spectral`: the designated count is the sum of independent trials with means `λ`
  (`generating = trials λ`), the draft's "`N ∼ ∑ Z_j`".
* `occ_spectral`: `P(N > 0) = 1 − ∏_j (1 − λ_j)` (`Single.occ`), the occupancy identity.
* `mean_spectral`: `∑_j λ_j = E N`.
* `top_spectral`: with a forced exit and a positive semidefinite kernel, some `λ_j ≥ 1 + M − p`
  (`Spectral.top_trial` for the eigenvalue trials).
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix Polynomial
open Reservations.Exterior.Trials (generating trials gen_eval trials_eval gen_mean trials_mean)

variable {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]

theorem det_conj_diag {n : Type} [Fintype n] [DecidableEq n] (V : Matrix n n ℝ) (lam : n → ℝ)
    (hV : Vᵀ * V = 1) (c : ℝ) :
    (1 + c • (V * diagonal lam * Vᵀ)).det = ∏ j, (1 + c * lam j) := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have h1 : (1 : Matrix n n ℝ) + c • (V * diagonal lam * Vᵀ) =
      V * diagonal (fun j => 1 + c * lam j) * Vᵀ := by
    rw [show diagonal (fun j => 1 + c * lam j) = 1 + c • diagonal lam by
      ext i j; by_cases hij : i = j <;> simp [diagonal_apply, hij],
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV', Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, det_mul, det_mul, det_transpose, det_diagonal]
  have := det_orth_sq hV
  calc V.det * (∏ j, (1 + c * lam j)) * V.det = (V.det * V.det) * ∏ j, (1 + c * lam j) := by ring
    _ = _ := by rw [this, one_mul]

section
variable {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}

/-- **The designated count is a sum of independent trials with the eigenvalue means.** -/
theorem count_spectral (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ)
    (lam : S → ℝ) (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) :
    generating q (fun w => (X w ∩ S).card) = trials lam := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro t _
  simp only [Set.mem_ofPred_eq]
  rw [gen_eval, count_avg h S t, hK, det_conj_diag V lam hV, trials_eval]
  exact prod_congr rfl fun j _ => by ring

/-- `∑_j λ_j = E N`. -/
theorem mean_spectral (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ)
    (lam : S → ℝ) (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) :
    ∑ j, lam j = q.avg (fun w => ((X w ∩ S).card : ℝ)) := by
  rw [← trials_mean, ← count_spectral h S V lam hV hK, gen_mean]

/-- **The occupancy identity** `P(N > 0) = 1 − ∏_j (1 − λ_j)`. -/
theorem occ_spectral (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ)
    (lam : S → ℝ) (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) :
    q.avg (fun w => Single.occ (X w ∩ S).card) = 1 - ∏ j, (1 - lam j) := by
  have h0 := count_avg h S 0
  rw [hK, det_conj_diag V lam hV] at h0
  have hpt : ∀ w, Single.occ (X w ∩ S).card = 1 - (0:ℝ) ^ (X w ∩ S).card := by
    intro w
    unfold Single.occ
    rcases Nat.eq_zero_or_pos (X w ∩ S).card with hz | hz
    · rw [hz]; simp
    · rw [if_pos hz, zero_pow hz.ne']; ring
  rw [funext hpt, q.avg_sub (fun _ => 1) (fun w => (0:ℝ) ^ (X w ∩ S).card), q.avg_const, h0]
  congr 1
  exact prod_congr rfl fun j _ => by ring

/-- **The largest eigenvalue trial** `λ_{t₁} ≥ 1 + M − p` (forced exit, `K ⪰ 0`). -/
theorem top_spectral (h : Determinantal q X K) (hK0 : K.PosSemidef)
    (hforce : ∀ w, q.mass w ≠ 0 → (X w).Nonempty) (S : Finset E) (V : Matrix S S ℝ)
    (lam : S → ℝ) (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ)
    (hpos : 0 < 1 + q.avg (fun w => ((X w ∩ S).card : ℝ)) -
      q.avg (fun w => ((X w).card : ℝ))) :
    ∃ j, 1 + q.avg (fun w => ((X w ∩ S).card : ℝ)) - q.avg (fun w => ((X w).card : ℝ)) ≤
      lam j := by
  have hgap : ∑ e ∈ univ \ S, K e e = q.avg (fun w => ((X w).card : ℝ)) -
      q.avg (fun w => ((X w ∩ S).card : ℝ)) := by
    rw [card_avg h S, show q.avg (fun w => ((X w).card : ℝ)) =
      q.avg (fun w => ((X w ∩ univ).card : ℝ)) by simp only [inter_univ], card_avg h univ,
      ← sum_sdiff (subset_univ S)]
    ring
  have hc : 0 < 1 - ∑ e ∈ univ \ S, K e e := by rw [hgap]; linarith
  obtain ⟨j, hj⟩ := top_trial h hK0 hforce S lam (count_spectral h S V lam hV hK) hc
  exact ⟨j, by rw [hgap] at hj; linarith⟩

end

end Reservations.Exterior.Spectral
