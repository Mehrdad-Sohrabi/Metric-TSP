import Reservations.LayerMean

/-!
# Conditional means on the four-exit layer (Draft lines 1245–1274)

"For `M ≤ s²/(s+1)` we claim that `ν_i ≥ μ_i` at every child ... Thus on any subset the
conditional mean exceeds its ordinary mean by at most `s − M`. For larger `M` the prefix coupling
bounds this increase by `E(s − N)₊ ≤ (s − M + √((s − M)² + M))/2`. Through `M = 4` this is at most
... `1.4` for `s = 4`."  Here `s = 4`, `s²/(s+1) = 16/5`.

* `binExp_mode4`, `mode_four`: if `E N ≤ 16/5` then `P(N = 4) ≤ P(N − Z_j = 3)` for every `j`;
* `short_mean4`: `E(4 − N)₊ ≤ 7/5` when `E N ≥ 16/5` (by `Var N ≤ M`, squaring);
* `four_set_mean`: for a determinantal law with an orthogonal diagonalization on the designated
  exits `Sx` and **any** set `C' ⊆ Sx` of exits (one child, or the union of two),
  `E[|X ∩ C'|; N = 4] ≤ P(N = 4) (E|X ∩ C'| + inc(M))` with `inc(M) = 4 − M` for `M ≤ 16/5`
  and `7/5` above.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix
set_option linter.unusedSectionVars false
set_option linter.deprecated false

section trials
variable {J : Type} [Fintype J] [DecidableEq J]

/-- `E(4 − N)₊ ≤ 7/5` for `E N ≥ 16/5`, from `E N² ≤ M + M²`. -/
theorem short_mean4 (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1)
    (hM : 16/5 ≤ ∑ j, lam j) :
    Prefix.E lam univ (fun U => max 0 ((4:ℝ) - U.card)) ≤ 7/5 := by
  set M := ∑ j, lam j with hMdef
  set c : ℝ := M - 6/5 with hc
  have hc0 : 0 < c := by linarith
  have hpt : ∀ U : Finset J, max 0 ((4:ℝ) - U.card) ≤
      (2 + (16 + c^2)/(4*c)) + (-(1/2) - 2/c) * (U.card : ℝ) +
        1/(4*c) * (U.card : ℝ) ^ 2 := by
    intro U
    set X : ℝ := 4 - U.card with hX
    have e : (2 + (16 + c^2)/(4*c)) + (-(1/2) - 2/c) * (U.card : ℝ) +
        1/(4*c) * (U.card : ℝ) ^ 2 = X/2 + (X^2 + c^2)/(4*c) := by
      rw [hX]; field_simp; ring
    rw [e]
    have e1 : X/2 + (X^2 + c^2)/(4*c) = (X + c)^2/(4*c) := by field_simp; ring
    have e2 : X/2 + (X^2 + c^2)/(4*c) - X = (X - c)^2/(4*c) := by field_simp; ring
    refine max_le ?_ ?_
    · rw [e1]; positivity
    · have : 0 ≤ (X - c)^2/(4*c) := by positivity
      linarith
  have h1 := prefix_mono lam hq univ hpt
  rw [prefix_add, prefix_add] at h1
  have hc1 : Prefix.E lam univ (fun _ => 2 + (16 + c^2)/(4*c)) = 2 + (16 + c^2)/(4*c) := by
    have := prefix_smul lam univ (2 + (16 + c^2)/(4*c)) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, Prefix.E_one, mul_one]
  rw [hc1, prefix_smul, prefix_smul, prefix_card] at h1
  have h2 := prefix_card_sq lam hq
  have hγ : 0 ≤ 1/(4*c) := by positivity
  have h3 : 1/(4*c) * Prefix.E lam univ (fun U => (U.card : ℝ) ^ 2) ≤ 1/(4*c) * (M + M^2) :=
    mul_le_mul_of_nonneg_left h2 hγ
  have key : (2 + (16 + c^2)/(4*c)) + (-(1/2) - 2/c) * M + 1/(4*c) * (M + M^2) - 7/5 =
      (226/25 - 23/5 * c)/(4*c) := by
    have hM' : M = c + 6/5 := by rw [hc]; ring
    have hcne : c ≠ 0 := hc0.ne'
    rw [hM']
    field_simp
    ring
  have h4 : (226/25 - 23/5 * c)/(4*c) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

/-- **The binomial case**: for `k + Bin(m, x)` of mean at most `16/5`, `P(= 3) ≥ P(= 4)`. -/
theorem binExp_mode4 (k m : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hkm : (k:ℝ) + m * x ≤ 16/5) :
    0 ≤ BinomialLaw.binExp (fun n => (if n = 3 then (1:ℝ) else 0) - (if n = 4 then 1 else 0))
      k m x := by
  unfold BinomialLaw.binExp
  simp only [sub_mul, sum_sub_distrib, binExp_ind]
  have hmx : 0 ≤ (m:ℝ) * x := mul_nonneg (Nat.cast_nonneg m) hx0
  rcases (show k ≤ 3 ∨ k = 4 ∨ 5 ≤ k by omega) with hk | hk | hk
  · rw [if_pos hk, if_pos (by omega)]
    obtain ⟨v, hv⟩ : ∃ v, 4 - k = v + 1 := ⟨3 - k, by omega⟩
    have e2 : 3 - k = v := by omega
    have hv3 : v ≤ 3 := by omega
    have hkv : (k:ℝ) = 3 - v := by
      have : k + v = 3 := by omega
      have : (k:ℝ) + v = 3 := by exact_mod_cast this
      linarith
    rw [hv, e2]
    by_cases hvm : v + 1 ≤ m
    · have hvm' : ((v:ℝ) + 1) ≤ m := by exact_mod_cast hvm
      have hh := mul_le_mul_of_nonneg_right hvm' hx0
      have hstep : ((m:ℝ) + 1) * x ≤ v + 1 := by
        interval_cases v <;> push_cast at hkv hh ⊢ <;> nlinarith
      have := binW_step hvm hx0 hx1 hstep
      linarith
    · rw [binW_big (m := m) (y := v + 1) (by omega)]
      linarith [binW_nonneg m hx0 hx1 v]
  · exfalso
    subst hk
    push_cast at hkm
    linarith
  · rw [if_neg (by omega), if_neg (by omega)]
    simp

/-- **The mode** for `s = 4` (Draft: "`N − Z_j` is at least as likely at `s − 1` as at `s`"):
if `E N ≤ 16/5` then `P(N = 4) ≤ P(N − Z_j = 3)`. -/
theorem mode_four (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) (j : J)
    (hM : ∑ k, lam k ≤ 16/5) :
    Prefix.cnt lam univ 4 ≤ Prefix.cnt lam (univ.erase j) 3 := by
  have hu : insert j (univ.erase j) = (univ : Finset J) := insert_erase (mem_univ j)
  have hj := notMem_erase j (univ : Finset J)
  have hc4 : Prefix.cnt lam univ 4 = (1 - lam j) * Prefix.cnt lam (univ.erase j) 4 +
      lam j * Prefix.cnt lam (univ.erase j) 3 := by
    have := Prefix.cnt_insert_succ (q := lam) hj 3
    rw [hu] at this
    exact this
  rw [hc4]
  suffices h : Prefix.cnt lam (univ.erase j) 4 ≤ Prefix.cnt lam (univ.erase j) 3 by
    have h0 := hq j
    nlinarith [Prefix.cnt_nonneg hq (univ.erase j) 3]
  set lam' := Function.update lam j 0 with hlam'
  have hq' : ∀ k, lam' k ∈ Set.Icc (0:ℝ) 1 := by
    intro k
    rcases eq_or_ne k j with rfl | hk
    · rw [hlam', Function.update_self]; exact ⟨le_rfl, zero_le_one⟩
    · rw [hlam', Function.update_of_ne hk]; exact hq k
  have hsum : ∑ k, lam' k ≤ 16/5 := by
    refine le_trans (sum_le_sum fun k _ => ?_) hM
    rcases eq_or_ne k j with rfl | hk
    · rw [hlam', Function.update_self]; exact (hq k).1
    · rw [hlam', Function.update_of_ne hk]
  set g : ℕ → ℝ := fun n => (if n = 3 then (1:ℝ) else 0) - (if n = 4 then 1 else 0) with hg
  have hE : Prefix.cnt lam (univ.erase j) 3 - Prefix.cnt lam (univ.erase j) 4 =
      TSPGap.Bernoulli.expect g lam' := by
    unfold Prefix.cnt Prefix.layer
    rw [← prefix_sub]
    have := prefix_zero_trial lam hj (fun U => g U.card)
    rw [hu] at this
    rw [TSPGap.Bernoulli.expect_def]
    have e2 : Prefix.E lam (univ.erase j)
        (fun U => (if U.card = 3 then (1:ℝ) else 0) - (if U.card = 4 then 1 else 0)) =
        Prefix.E lam (univ.erase j) (fun U => g U.card) := rfl
    rw [e2, ← this]
    unfold Prefix.E
    rw [powerset_univ]
    exact sum_congr rfl fun t _ => mul_comm _ _
  have hnn := BinomialLaw.expect_nonneg_of_binomial g lam' hq'
    (fun k m x h0 h1 hk => binExp_mode4 k m x h0 h1 (by rw [hk]; exact hsum))
  linarith

end trials

section law
variable {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]

/-- **The four-exit layer mean of any set of designated exits** (Draft lines 1245–1274): for a
determinantal law with an orthogonal diagonalization on `Sx` and `C' ⊆ Sx`,
`E[|X ∩ C'|; N = 4] ≤ P(N = 4) (E|X ∩ C'| + inc(M))`, `inc(M) = 4 − M` for `M ≤ 16/5`, else
`7/5`. -/
theorem four_set_mean (q : Law Ω) (X : Ω → Finset E) (K : Matrix E E ℝ)
    (hdet : Determinantal q X K) (Sx : Finset E) (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ)
    (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1) (hV : Vᵀ * V = 1) (hK : sub K Sx = V * diagonal lam * Vᵀ)
    (C' : Finset E) (hC' : C' ⊆ Sx) :
    q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ C').card : ℝ) else 0) ≤
      q.avg (fun w => if (X w ∩ Sx).card = 4 then (1:ℝ) else 0) *
        (q.avg (fun w => ((X w ∩ C').card : ℝ)) +
          (if q.avg (fun w => ((X w ∩ Sx).card : ℝ)) ≤ 16/5 then
            4 - q.avg (fun w => ((X w ∩ Sx).card : ℝ)) else 7/5)) := by
  have hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1 := fun j => hl j
  have hcol : ∀ j, ∑ s, V s j ^ 2 = 1 := by
    intro j
    have := congrFun (congrFun hV j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
    rw [← this]
    exact sum_congr rfl fun s _ => by ring
  have hA01 : ∀ D : Finset E, ∀ j, 0 ≤ ∑ s ∈ childIn Sx D, V s j ^ 2 ∧
      ∑ s ∈ childIn Sx D, V s j ^ 2 ≤ 1 := by
    intro D j
    refine ⟨sum_nonneg fun s _ => sq_nonneg _, ?_⟩
    rw [← hcol j]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => sq_nonneg _)
  -- the first formula for a subset of the designated exits
  have hfirst : ∀ D : Finset E, D ⊆ Sx → ∀ φ : ℕ → ℝ,
      q.avg (fun w => ((X w ∩ D).card : ℝ) * φ (X w ∩ Sx).card) =
      Prefix.E lam univ (fun U => (∑ j ∈ U, ∑ s ∈ childIn Sx D, V s j ^ 2) * φ U.card) := by
    intro D hD φ
    have h1 := first_formula hdet Sx V lam hl hV hK (childIn Sx D) φ
    rw [childIn_map hD] at h1
    rw [← mark_sum lam hl (fun j => ∑ s ∈ childIn Sx D, V s j ^ 2) φ, ← h1]
  have hlaw : ∀ φ : ℕ → ℝ, q.avg (fun w => φ (X w ∩ Sx).card) =
      Prefix.E lam univ (fun U => φ U.card) := by
    intro φ
    rw [BinomialLaw.avg_eq_expect lam (count_spectral hdet Sx V lam hV hK) φ,
      TSPGap.Bernoulli.expect_def]
    unfold Prefix.E
    rw [powerset_univ]
    exact sum_congr rfl fun t _ => mul_comm _ _
  set M := q.avg (fun w => ((X w ∩ Sx).card : ℝ)) with hMdef
  have hM : M = ∑ j, lam j := by
    rw [hMdef, hlaw (fun n => (n : ℝ)), prefix_card]
  set π := q.avg (fun w => if (X w ∩ Sx).card = 4 then (1:ℝ) else 0) with hπdef
  have hπ : π = Prefix.cnt lam univ 4 := by
    rw [hπdef, hlaw (fun n => if n = 4 then (1:ℝ) else 0)]
    rfl
  have hπ0 : 0 ≤ π := by rw [hπ]; exact Prefix.cnt_nonneg hq _ _
  have hlayer : ∀ D : Finset E, D ⊆ Sx →
      q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ D).card : ℝ) else 0) =
      Prefix.E lam univ (fun U => (∑ j ∈ U, ∑ s ∈ childIn Sx D, V s j ^ 2) *
        (if U.card = 4 then (1:ℝ) else 0)) := by
    intro D hD
    rw [← hfirst D hD (fun n => if n = 4 then (1:ℝ) else 0)]
    congr 1
    funext w
    split_ifs <;> ring
  have hmean : ∀ D : Finset E, D ⊆ Sx → q.avg (fun w => ((X w ∩ D).card : ℝ)) =
      Prefix.E lam univ (fun U => ∑ j ∈ U, ∑ s ∈ childIn Sx D, V s j ^ 2) := by
    intro D hD
    have := hfirst D hD (fun _ => 1)
    simp only [mul_one] at this
    exact this
  by_cases h2 : M ≤ 16/5
  · rw [if_pos h2]
    -- the complement gains at least its mean on the layer
    set C'' := Sx \ C' with hC''
    have hD'' : C'' ⊆ Sx := sdiff_subset
    have hgain : π * q.avg (fun w => ((X w ∩ C'').card : ℝ)) ≤
        q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ C'').card : ℝ) else 0) := by
      rw [hlayer C'' hD'', hmean C'' hD'']
      have e1 : Prefix.E lam univ (fun U => ∑ j ∈ U, ∑ s ∈ childIn Sx C'', V s j ^ 2) =
          Prefix.E lam univ (fun U => (∑ j ∈ U, ∑ s ∈ childIn Sx C'', V s j ^ 2) *
            (fun _ => (1:ℝ)) U.card) :=
        Prefix.E_congr fun U _ => by simp
      rw [e1, mark_split lam (fun j => ∑ s ∈ childIn Sx C'', V s j ^ 2) (fun _ => (1:ℝ)),
        mark_split lam (fun j => ∑ s ∈ childIn Sx C'', V s j ^ 2)
          (fun n => if n = 4 then (1:ℝ) else 0), mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hc3 : Prefix.E lam (univ.erase j)
          (fun U => if U.card + 1 = 4 then (1:ℝ) else 0) =
          Prefix.cnt lam (univ.erase j) 3 := by
        unfold Prefix.cnt Prefix.layer
        refine Prefix.E_congr fun U _ => ?_
        by_cases hU : U.card = 3
        · simp [hU]
        · have : U.card + 1 ≠ 4 := by omega
          simp [hU, this]
      have h1' : Prefix.E lam (univ.erase j) (fun _ => (1:ℝ)) = 1 :=
        Prefix.E_one (q := lam) _
      rw [hc3, h1']
      have hmode := mode_four lam hq j (by rw [← hM]; exact h2)
      rw [← hπ] at hmode
      have hA0 := (hA01 C'' j).1
      have hl0 := (hq j).1
      have := mul_nonneg hA0 hl0
      nlinarith
    -- the two parts of the layer
    have hsplit : ∀ w, ((X w ∩ C').card : ℝ) + ((X w ∩ C'').card : ℝ) =
        ((X w ∩ Sx).card : ℝ) := by
      intro w
      have e1 : X w ∩ C' = (X w ∩ Sx) ∩ C' := by
        ext e
        simp only [mem_inter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hC' h2⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      have e2 : X w ∩ C'' = (X w ∩ Sx) \ C' := by
        ext e
        simp only [hC'', mem_inter, mem_sdiff]
        tauto
      rw [e1, e2, ← Nat.cast_add, add_comm, card_sdiff_add_card_inter]
    have htot : q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ C').card : ℝ) else 0) +
        q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ C'').card : ℝ) else 0) = 4 * π := by
      rw [← q.avg_add, hπdef, ← q.avg_smul]
      congr 1
      funext w
      split_ifs with h
      · rw [hsplit w, h]; norm_num
      · simp
    have hmtot : q.avg (fun w => ((X w ∩ C').card : ℝ)) +
        q.avg (fun w => ((X w ∩ C'').card : ℝ)) = M := by
      rw [← q.avg_add, hMdef]
      congr 1
      funext w
      exact hsplit w
    nlinarith
  · rw [if_neg h2]
    push Not at h2
    have hc := coupling_layer lam hq (fun j => ∑ s ∈ childIn Sx C', V s j ^ 2) (hA01 C') 4
    have hs := short_mean4 lam hq (by rw [← hM]; linarith)
    have hlay : q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ C').card : ℝ) else 0) =
        Prefix.layer lam univ 4 (fun U => ∑ j ∈ U, ∑ s ∈ childIn Sx C', V s j ^ 2) := by
      rw [hlayer C' hC']
      unfold Prefix.layer
      refine Prefix.E_congr fun U _ => ?_
      split_ifs <;> ring
    rw [hlay]
    rw [← hπ, ← hmean C' hC'] at hc
    push_cast at hc hs ⊢
    nlinarith [mul_le_mul_of_nonneg_left hs hπ0]

end law

end Reservations.Exterior.Spectral
