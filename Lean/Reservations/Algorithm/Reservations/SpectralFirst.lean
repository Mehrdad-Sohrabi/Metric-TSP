import Reservations.SpectralCount
import Reservations.ChildMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The first derivative formula for a determinantal exit law (Draft lines 1182–1189)

"For a child of positive mean let `A` be the Gram matrix of these orthonormal eigenvectors
restricted to the child's labels, and put `h_j = q_j A_jj/μ_i`. These weights sum to one.
Differentiating the determinant once ... gives
`E[N_i t^{N−1}] = ∑_j q_j A_jj ∏_{l≠j}(1−q_l+tq_l)`."

The orthogonal diagonalization `K_S = V diag(λ) Vᵀ` (`Vᵀ V = 1`) is a hypothesis here; it is the
spectral theorem for the symmetric matrix `K_S` (Mathlib's `Matrix.IsHermitian.spectral_theorem`,
whose modules are not prebuilt in this workspace).

* `restrict_avg`: `E ∏_{e ∈ X ∩ S} y_e = det(1 + K_S (diag y − 1))`.
* `mark_avg`: `E[1{e ∈ X} t^{|X ∩ S|}] = t · det(updateCol (1 + (t−1)K_S) e (K_S e))`, i.e.
  `t · (adj(1 + (t−1)K_S) K_S)_{ee}` (Cramer), with no invertibility needed.
* `adjugate_conj`: for orthogonal `V`, `adj(V D Vᵀ) = V adj(D) Vᵀ`.
* `mark_spectral`: `E[1{e ∈ X} t^{|X∩S|}] = t ∑_j V_ej² λ_j ∏_{l≠j}(1 + (t−1)λ_l)`.
* `first_poly`: summing over a child `C ⊆ S`,
  `E[|X ∩ C| t^{|X∩S|}] = t ∑_j A_jj λ_j ∏_{l≠j}(1 + (t−1)λ_l)`, `A_jj = ∑_{e∈C} V_ej²`;
  and `weights_sum`: `∑_j λ_j A_jj = E|X ∩ C|` (the draft's "weights sum to one").
* `trialLaw`, `trial_prod`, `trial_drop`: independent trials as a law of the success set `T`,
  with `E t^{|T| − Z_j} = ∏_{l≠j}(a_l t + 1 − a_l)`.
* `sum_eq_of_gen`: two finite combinations with the same generating function at every real `t`
  have the same expectation of every `f : ℕ → ℝ`.
* `first_formula`: `E[|X ∩ C| f(|X ∩ S|)] = ∑_j λ_j A_jj E f(1 + |T| − Z_j)` for every `f`,
  under the trial law of the eigenvalues — with `f = ℓ(r, ·)` this is the `first` input of
  `Single.endpoint_hit` in the `ChildMatrix.Lfun` form: `first_input`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix

variable {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]

section
variable {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}

theorem selT_mul_apply {n : Type} (S : Finset E) (M : Matrix S n ℝ) (e : E) (j : n) :
    ((sel S)ᵀ * M) e j = if h : e ∈ S then M ⟨e, h⟩ j else 0 := by
  simp only [Matrix.mul_apply, transpose_apply, sel, ite_mul, one_mul, zero_mul]
  split
  · rename_i h
    rw [Fintype.sum_eq_single ⟨e, h⟩]
    · simp
    · intro s hs
      have : (s : E) ≠ e := fun h' => hs (Subtype.ext h')
      simp [this]
  · rename_i h
    refine Fintype.sum_eq_zero _ fun s => ?_
    have : (s : E) ≠ e := fun h' => h (h' ▸ s.2)
    simp [this]

theorem mul_sel_apply {m : Type} (S : Finset E) (M : Matrix m S ℝ) (i : m) (e : E) :
    (M * sel S) i e = if h : e ∈ S then M i ⟨e, h⟩ else 0 := by
  simp only [Matrix.mul_apply, sel, mul_ite, mul_one, mul_zero]
  split
  · rename_i h
    rw [Fintype.sum_eq_single ⟨e, h⟩]
    · simp
    · intro s hs
      have : (s : E) ≠ e := fun h' => hs (Subtype.ext h')
      simp [this]
  · rename_i h
    refine Fintype.sum_eq_zero _ fun s => ?_
    have : (s : E) ≠ e := fun h' => h (h' ▸ s.2)
    simp [this]

/-- The joint generating function of the counts inside `S`. -/
theorem restrict_avg (h : Determinantal q X K) (S : Finset E) (y : E → ℝ) :
    q.avg (fun w => ∏ e ∈ X w ∩ S, y e) =
      (1 + sub K S * (diagonal (fun s : S => y s) - 1)).det := by
  have hz := h (fun e => if e ∈ S then y e else 1)
  have hl : (fun w => ∏ e ∈ X w, (if e ∈ S then y e else 1)) = fun w => ∏ e ∈ X w ∩ S, y e := by
    funext w
    rw [prod_ite, prod_const_one, mul_one, filter_mem_eq_inter]
  rw [hl] at hz
  rw [hz]
  have hd : diagonal (fun e => if e ∈ S then y e else 1) - 1 =
      (sel S)ᵀ * (diagonal (fun s : S => y s) - 1) * sel S := by
    ext e e'
    rw [mul_sel_apply, Matrix.sub_apply, diagonal_apply, Matrix.one_apply]
    by_cases he' : e' ∈ S
    · rw [dif_pos he', selT_mul_apply]
      by_cases he : e ∈ S
      · rw [dif_pos he, Matrix.sub_apply, diagonal_apply, Matrix.one_apply]
        by_cases hee : e = e'
        · subst hee; simp [he]
        · have : (⟨e, he⟩ : S) ≠ ⟨e', he'⟩ := fun h' => hee (congrArg Subtype.val h')
          simp [hee, this]
      · rw [dif_neg he]
        have hee : e ≠ e' := fun h' => he (h' ▸ he')
        simp [hee]
    · rw [dif_neg he']
      by_cases hee : e = e'
      · subst hee; simp [he']
      · simp [hee]
  have hm : K * ((sel S)ᵀ * (diagonal (fun s : S => y s) - 1) * sel S) =
      (K * (sel S)ᵀ * (diagonal (fun s : S => y s) - 1)) * sel S := by
    simp only [Matrix.mul_assoc]
  rw [hd, hm, det_one_add_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sel_mul_mul]

/-- One marked exit: `E[1{e ∈ X} t^{|X ∩ S|}] = t · det(updateCol B e (K_S e))` with
`B = 1 + (t−1) K_S`. -/
theorem mark_avg (h : Determinantal q X K) (S : Finset E) (s0 : S) (t : ℝ) :
    q.avg (fun w => (if (s0 : E) ∈ X w then (1:ℝ) else 0) * t ^ (X w ∩ S).card) =
      t * (updateCol (1 + (t - 1) • sub K S) s0 (fun i => sub K S i s0)).det := by
  set B : Matrix S S ℝ := 1 + (t - 1) • sub K S with hB
  -- the generating function with the marked variable set to zero
  have h0 := restrict_avg h S (fun e => if e = (s0 : E) then 0 else t)
  have hl : (fun w => ∏ e ∈ X w ∩ S, (if e = (s0 : E) then (0:ℝ) else t)) =
      fun w => t ^ (X w ∩ S).card - (if (s0 : E) ∈ X w then (1:ℝ) else 0) * t ^ (X w ∩ S).card := by
    funext w
    by_cases hm : (s0 : E) ∈ X w
    · rw [prod_eq_zero (f := fun e => if e = (s0 : E) then (0:ℝ) else t)
        (mem_inter.mpr ⟨hm, s0.2⟩) (by simp), if_pos hm]
      ring
    · rw [if_neg hm, zero_mul, sub_zero, prod_ite_of_false, prod_const]
      intro e he h'
      exact hm (h' ▸ (mem_inter.mp he).1)
  rw [hl, q.avg_sub, count_avg h S t] at h0
  have hmat : (1 : Matrix S S ℝ) + sub K S * (diagonal (fun s : S =>
      if (s : E) = (s0 : E) then (0:ℝ) else t) - 1) =
      updateCol B s0 ((fun i => B i s0) + (-t) • (fun i => sub K S i s0)) := by
    ext i j
    by_cases hj : j = s0
    · subst hj
      simp only [updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hB, Matrix.add_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, diagonal_apply, one_apply]
      rw [Finset.sum_eq_single j]
      · simp
        ring
      · intro k _ hk
        simp [hk, Ne.symm hk]
      · simp
    · have hj' : (j : E) ≠ (s0 : E) := fun h' => hj (Subtype.ext h')
      simp only [updateCol_ne hj, hB, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.sub_apply, diagonal_apply, one_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp [hj']
        ring
      · intro k _ hk
        simp [hk, Ne.symm hk]
      · simp
  rw [hmat, det_updateCol_add, det_updateCol_smul] at h0
  have hself : updateCol B s0 (fun i => B i s0) = B := by
    ext i j
    by_cases hj : j = s0
    · subst hj; simp
    · simp [updateCol_ne hj]
  rw [hself] at h0
  linarith

end

/-! ### Conjugation by an orthogonal matrix -/

section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem adjugate_orth {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) : adjugate V = V.det • Vᵀ := by
  have h := congrArg (fun M => Vᵀ * M) (mul_adjugate V)
  simp only [← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
  exact h

theorem det_orth_sq {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) : V.det * V.det = 1 := by
  have h := congrArg det hV
  rwa [det_mul, det_transpose, det_one] at h

theorem adjugate_conj {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) (D : Matrix n n ℝ) :
    adjugate (V * D * Vᵀ) = V * adjugate D * Vᵀ := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hT : (Vᵀ)ᵀ * Vᵀ = 1 := by rw [transpose_transpose]; exact hV'
  rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_orth hV, adjugate_orth hT,
    transpose_transpose, det_transpose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, det_orth_sq hV, one_smul, Matrix.mul_assoc]

end

section
variable {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}

/-- One marked exit in the eigenbasis. -/
theorem mark_spectral (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ) (lam : S → ℝ)
    (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) (s0 : S) (t : ℝ) :
    q.avg (fun w => (if (s0 : E) ∈ X w then (1:ℝ) else 0) * t ^ (X w ∩ S).card) =
      t * ∑ j, V s0 j ^ 2 * (lam j * ∏ l ∈ univ.erase j, (1 + (t - 1) * lam l)) := by
  rw [mark_avg h S s0 t, ← cramer_apply, cramer_eq_adjugate_mulVec]
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hB : (1 : Matrix S S ℝ) + (t - 1) • sub K S =
      V * diagonal (fun l => 1 + (t - 1) * lam l) * Vᵀ := by
    rw [hK, show diagonal (fun l => 1 + (t - 1) * lam l) =
      1 + (t - 1) • diagonal lam by ext i j; by_cases hij : i = j <;> simp [diagonal_apply, hij],
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV', Matrix.mul_smul, Matrix.smul_mul]
  have hcol : (fun i => sub K S i s0) = sub K S *ᵥ Pi.single s0 1 := by
    rw [mulVec_single_one]; rfl
  rw [hB, adjugate_conj hV, adjugate_diagonal, hcol, mulVec_mulVec, hK]
  have hprod : V * diagonal (fun i => ∏ j ∈ univ.erase i, (1 + (t - 1) * lam j)) * Vᵀ *
      (V * diagonal lam * Vᵀ) = V * diagonal (fun j => lam j *
        ∏ l ∈ univ.erase j, (1 + (t - 1) * lam l)) * Vᵀ := by
    have e1 : V * diagonal (fun i => ∏ j ∈ univ.erase i, (1 + (t - 1) * lam j)) * Vᵀ *
        (V * diagonal lam * Vᵀ) = V * (diagonal (fun i => ∏ j ∈ univ.erase i,
          (1 + (t - 1) * lam j)) * (Vᵀ * V) * diagonal lam) * Vᵀ := by
      simp only [Matrix.mul_assoc]
    rw [e1, hV, Matrix.mul_one, diagonal_mul_diagonal]
    congr 3
    funext j
    ring
  rw [hprod, mulVec_single_one]
  congr 1
  simp only [col_apply, Matrix.mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  exact sum_congr rfl fun j _ => by ring

/-- **The first derivative formula** for a child `C ⊆ S`. -/
theorem first_poly (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ) (lam : S → ℝ)
    (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) (C : Finset S) (t : ℝ) :
    q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) *
        t ^ (X w ∩ S).card) =
      t * ∑ j, (∑ s ∈ C, V s j ^ 2) * (lam j * ∏ l ∈ univ.erase j, (1 + (t - 1) * lam l)) := by
  have hc (w : Ω) : ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) * t ^ (X w ∩ S).card =
      ∑ s ∈ C, (if (s : E) ∈ X w then (1:ℝ) else 0) * t ^ (X w ∩ S).card := by
    rw [← sum_mul, inter_comm, ← filter_mem_eq_inter, card_filter, Nat.cast_sum, sum_map]
    congr 1
    exact sum_congr rfl fun s _ => by by_cases hs : (s : E) ∈ X w <;> simp [hs]
  rw [funext hc, q.avg_sum C]
  simp_rw [mark_spectral h S V lam hV hK _ t]
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul]

/-- The weights `λ_j A_jj` sum to the child mean. -/
theorem weights_sum (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ) (lam : S → ℝ)
    (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) (C : Finset S) :
    ∑ j, lam j * (∑ s ∈ C, V s j ^ 2) =
      q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ)) := by
  have h1 := first_poly h S V lam hV hK C 1
  simp only [one_pow, mul_one, sub_self, zero_mul, add_zero, prod_const_one, one_mul] at h1
  rw [h1]
  exact sum_congr rfl fun j _ => by ring

end

/-! ### Independent trials as a law, and the formula for every function -/

section
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Independent trials with means `a`, as a law of the success set. -/
def trialLaw (a : J → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) 1) : Law (Finset J) where
  mass T := TSPGap.Bernoulli.atomProb a T
  nonneg T := mul_nonneg (prod_nonneg fun i _ => (ha i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (ha i).2)
  normalized := by rw [← TSPGap.Bernoulli.sum_atomProb a, powerset_univ]

theorem trial_prod (a : J → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) 1) (x : J → ℝ) :
    (trialLaw a ha).avg (fun T => ∏ i ∈ T, x i) = ∏ i, (a i * x i + (1 - a i)) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun T _ => ?_
  simp only [trialLaw, TSPGap.Bernoulli.atomProb, prod_mul_distrib]
  ring

theorem trial_drop (a : J → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) 1) (j : J) (t : ℝ) :
    (trialLaw a ha).avg (fun T => t ^ (1 + T.card - EightCoord.zeta T j)) =
      t * ∏ l ∈ univ.erase j, (a l * t + (1 - a l)) := by
  have hx : ∀ T : Finset J, t ^ (1 + T.card - EightCoord.zeta T j) =
      t * ∏ i ∈ T, (if i = j then 1 else t) := by
    intro T
    rw [prod_ite, prod_const_one, one_mul, prod_const, filter_ne', ← pow_succ']
    congr 1
    unfold EightCoord.zeta
    by_cases hj : j ∈ T
    · rw [if_pos hj, card_erase_of_mem hj]
      have := card_pos.mpr ⟨j, hj⟩
      omega
    · rw [if_neg hj, erase_eq_of_notMem hj]
      omega
  rw [funext hx, (trialLaw a ha).avg_smul t (fun T => ∏ i ∈ T, (if i = j then 1 else t)),
    trial_prod, ← mul_prod_erase univ _ (mem_univ j)]
  rw [if_pos rfl, mul_one, add_sub_cancel, one_mul]
  exact congrArg _ (prod_congr rfl fun x hx => by rw [if_neg (ne_of_mem_erase hx)])

end

/-- Two finite combinations with the same generating function have the same expectation of
every function. -/
theorem sum_eq_of_gen {α β : Type} (s : Finset α) (s' : Finset β) (u : α → ℝ) (u' : β → ℝ)
    (N : α → ℕ) (N' : β → ℕ)
    (h : ∀ t : ℝ, ∑ a ∈ s, u a * t ^ N a = ∑ b ∈ s', u' b * t ^ N' b) (f : ℕ → ℝ) :
    ∑ a ∈ s, u a * f (N a) = ∑ b ∈ s', u' b * f (N' b) := by
  classical
  let P : Polynomial ℝ := ∑ a ∈ s, Polynomial.C (u a) * Polynomial.X ^ N a
  let P' : Polynomial ℝ := ∑ b ∈ s', Polynomial.C (u' b) * Polynomial.X ^ N' b
  have hP : P = P' := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    simp only [Set.mem_ofPred_eq, P, P', Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact h t
  let R : Finset ℕ := s.image N ∪ s'.image N'
  have key : ∀ {γ : Type} (s₀ : Finset γ) (v : γ → ℝ) (M : γ → ℕ), (∀ c ∈ s₀, M c ∈ R) →
      ∑ c ∈ s₀, v c * f (M c) = ∑ k ∈ R, f k *
        (∑ c ∈ s₀, Polynomial.C (v c) * Polynomial.X ^ M c).coeff k := by
    intro γ s₀ v M hM
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' R (M c), if_pos (hM c hc)]
    ring
  rw [key s u N (fun a ha => mem_union_left _ (mem_image_of_mem N ha)),
    key s' u' N' (fun b hb => mem_union_right _ (mem_image_of_mem N' hb))]
  change ∑ k ∈ R, f k * P.coeff k = ∑ k ∈ R, f k * P'.coeff k
  rw [hP]

section
variable {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}

/-- **The first derivative formula, for every function of the count.** -/
theorem first_formula (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ)
    (lam : S → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1)
    (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) (C : Finset S) (f : ℕ → ℝ) :
    q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) *
        f (X w ∩ S).card) =
      ∑ j, lam j * (∑ s ∈ C, V s j ^ 2) *
        (trialLaw lam hl).avg (fun T => f (1 + T.card - EightCoord.zeta T j)) := by
  -- both sides as finite combinations over `Ω` and over `S × Finset S`
  have hL : q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) *
      f (X w ∩ S).card) = ∑ w ∈ (univ : Finset Ω), (q.mass w *
        ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ)) * f (X w ∩ S).card := by
    unfold Law.avg
    exact sum_congr rfl fun w _ => by ring
  have hR (g : ℕ → ℝ) : ∑ j, lam j * (∑ s ∈ C, V s j ^ 2) *
      (trialLaw lam hl).avg (fun T => g (1 + T.card - EightCoord.zeta T j)) =
      ∑ x ∈ (univ : Finset (S × Finset S)), (lam x.1 * (∑ s ∈ C, V s x.1 ^ 2) *
        (trialLaw lam hl).mass x.2) * g (1 + x.2.card - EightCoord.zeta x.2 x.1) := by
    rw [← univ_product_univ, sum_product]
    refine sum_congr rfl fun j _ => ?_
    unfold Law.avg
    rw [mul_sum]
    exact sum_congr rfl fun T _ => by ring
  rw [hL, hR f]
  apply sum_eq_of_gen
  intro t
  rw [← hR (fun k => t ^ k)]
  have h1 := first_poly h S V lam hV hK C t
  unfold Law.avg at h1
  rw [show (∑ w ∈ (univ : Finset Ω), q.mass w *
      ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) * t ^ (X w ∩ S).card) =
      ∑ w, q.mass w * (((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) *
        t ^ (X w ∩ S).card) from sum_congr rfl fun w _ => by ring, h1]
  simp_rw [trial_drop]
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : ∏ l ∈ univ.erase j, (1 + (t - 1) * lam l) =
      ∏ l ∈ univ.erase j, (lam l * t + (1 - lam l)) := prod_congr rfl fun l _ => by ring
  rw [e]
  ring

end

/-- **The `first` input of `Single.endpoint_hit`** for a child of positive mean, with the draft's
weights `h_j = λ_j A_jj / μ` and `L_j = E ℓ(r, 1 + N − Z_j)` (`ChildMatrix.Lfun`) under the trial
law of the eigenvalues. -/
theorem first_input {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}
    (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ)
    (lam : S → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1)
    (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) (C : Finset S) (r : ℝ)
    (hm : 0 < q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ))) :
    q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) *
        Single.lengthCharge r (X w ∩ S).card) =
      q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ)) *
        ∑ j, (lam j * (∑ s ∈ C, V s j ^ 2) /
          q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ))) *
          ChildMatrix.Lfun (trialLaw lam hl) (fun T => T) r j ∧
    ∑ j, lam j * (∑ s ∈ C, V s j ^ 2) /
      q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ)) = 1 ∧
    ∀ j, 0 ≤ lam j * (∑ s ∈ C, V s j ^ 2) /
      q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ)) := by
  set m := q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ)) with hmdef
  refine ⟨?_, ?_, fun j => div_nonneg (mul_nonneg (hl j).1
    (sum_nonneg fun s _ => sq_nonneg _)) hm.le⟩
  · rw [first_formula h S V lam hl hV hK C, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold ChildMatrix.Lfun
    field_simp
  · rw [← sum_div, weights_sum h S V lam hV hK C, ← hmdef, div_self hm.ne']

end Reservations.Exterior.Spectral
