import Reservations.SpectralBridge

/-!
# The conditional mean on the three-exit layer (Draft lines 1237–1264)

For independent trials `λ` on `J` (success set `U`, count `N = |U|`) and child weights
`a_j ∈ [0,1]` (`F(U) = ∑_{j ∈ U} a_j`):

* `mark_insert`, `drop_insert`, `zeta_erase`, `mark_sum`: the first derivative formula in the form
  `∑_j λ_j a_j E φ(1 + N − Z_j) = E[F(U) φ(N)]`.
* `take_gap`, `coupling_layer`: by the prefix coupling (`Prefix.coupling`),
  `E[F(U); N = s] ≤ P(N = s) (E F(U) + E(s − N)₊)` ("for larger `M` the prefix coupling bounds
  this increase by `E(s − N)₊`").
* `short_mean`: `E(3 − N)₊ ≤ 5/4` when `E N ≥ 35/16` (the draft's
  `(s − M + √((s − M)² + M))/2 ≤ 1.25` for `s = 3`, by `Var N ≤ M` and squaring).
* `binExp_mode`, `mode_three`: if `E N ≤ 9/4` then `P(N − Z_j = 2) ≥ P(N = 3)` for every `j`
  (Hoeffding's reduction `BinomialLaw.expect_nonneg_of_binomial` and the binomial ratio; the
  draft's "`N − Z_j` is at least as likely at `s − 1` as at `s`" for `M ≤ s²/(s+1)`).
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix
set_option linter.unusedSectionVars false
set_option linter.deprecated false

section trials
variable {J : Type} [Fintype J] [DecidableEq J]

/-! ### The first derivative formula in success-set form -/

theorem mark_insert (lam : J → ℝ) {j : J} {T : Finset J} (hj : j ∉ T) (F : Finset J → ℝ) :
    Prefix.E lam (insert j T) (fun U => if j ∈ U then F U else 0) =
      lam j * Prefix.E lam T (fun U => F (insert j U)) := by
  rw [Prefix.E_insert hj]
  have h0 : Prefix.E lam T (fun U => if j ∈ U then F U else 0) = 0 := by
    unfold Prefix.E
    refine sum_eq_zero fun U hU => ?_
    have : j ∉ U := fun h => hj (mem_powerset.mp hU h)
    simp [this]
  rw [h0, mul_zero, zero_add]
  congr 1
  exact Prefix.E_congr fun U _ => by rw [if_pos (mem_insert_self j U)]

theorem drop_insert (lam : J → ℝ) {j : J} {T : Finset J} (hj : j ∉ T) (G : Finset J → ℝ) :
    Prefix.E lam (insert j T) (fun U => G (U.erase j)) = Prefix.E lam T G := by
  rw [Prefix.E_insert hj]
  have h1 : Prefix.E lam T (fun U => G (U.erase j)) = Prefix.E lam T G :=
    Prefix.E_congr fun U hU => by
      rw [erase_eq_of_notMem (fun h => hj (mem_powerset.mp hU h))]
  have h2 : Prefix.E lam T (fun U => G ((insert j U).erase j)) = Prefix.E lam T G :=
    Prefix.E_congr fun U hU => by
      rw [erase_insert (fun h => hj (mem_powerset.mp hU h))]
  rw [h1, h2]
  ring

theorem zeta_erase (U : Finset J) (j : J) :
    1 + U.card - EightCoord.zeta U j = 1 + (U.erase j).card := by
  unfold EightCoord.zeta
  by_cases hj : j ∈ U
  · rw [if_pos hj, card_erase_of_mem hj]
    have := card_pos.mpr ⟨j, hj⟩
    omega
  · rw [if_neg hj, erase_eq_of_notMem hj]
    omega

theorem trialLaw_avg_prefix (lam : J → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1)
    (F : Finset J → ℝ) : (trialLaw lam hl).avg F = Prefix.E lam univ F := by
  unfold Law.avg trialLaw Prefix.E
  rw [powerset_univ]
  rfl

theorem prefix_sum {ι : Type} (lam : J → ℝ) (T : Finset J) (s : Finset ι)
    (f : ι → Finset J → ℝ) :
    Prefix.E lam T (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, Prefix.E lam T (f i) := by
  unfold Prefix.E
  simp only [mul_sum]
  rw [sum_comm]

theorem prefix_smul (lam : J → ℝ) (T : Finset J) (c : ℝ) (f : Finset J → ℝ) :
    Prefix.E lam T (fun U => c * f U) = c * Prefix.E lam T f := by
  unfold Prefix.E
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- One prescribed trial, at the level of the trial law: `E[1{j ∈ U} φ(N)] = λ_j E φ(1 + N − Z_j)`. -/
theorem mark_count (lam : J → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1) (j : J) (φ : ℕ → ℝ) :
    Prefix.E lam univ (fun U => if j ∈ U then φ U.card else 0) =
      lam j * (trialLaw lam hl).avg (fun T => φ (1 + T.card - EightCoord.zeta T j)) := by
  have hu : insert j (univ.erase j) = (univ : Finset J) := insert_erase (mem_univ j)
  have h1 := mark_insert lam (notMem_erase j (univ : Finset J)) (fun U => φ U.card)
  have h2 := drop_insert lam (notMem_erase j (univ : Finset J)) (fun U => φ (1 + U.card))
  rw [hu] at h1 h2
  rw [h1, trialLaw_avg_prefix]
  congr 1
  simp_rw [zeta_erase]
  rw [h2]
  refine Prefix.E_congr fun U hU => ?_
  have : j ∉ U := fun h => notMem_erase j (univ : Finset J) (mem_powerset.mp hU h)
  rw [card_insert_of_notMem this, add_comm]

/-- **The first derivative formula, success-set form**:
`∑_j λ_j a_j E φ(1 + N − Z_j) = E[(∑_{j ∈ U} a_j) φ(N)]`. -/
theorem mark_sum (lam : J → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1) (a : J → ℝ) (φ : ℕ → ℝ) :
    ∑ j, lam j * a j * (trialLaw lam hl).avg (fun T => φ (1 + T.card - EightCoord.zeta T j)) =
      Prefix.E lam univ (fun U => (∑ j ∈ U, a j) * φ U.card) := by
  have e : ∀ U : Finset J, (∑ j ∈ U, a j) * φ U.card =
      ∑ j, a j * (if j ∈ U then φ U.card else 0) := by
    intro U
    rw [sum_mul]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [e]
  rw [prefix_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [prefix_smul, mark_count lam hl j φ]
  ring

/-! ### The prefix coupling bound -/

theorem take_gap (a : J → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (l : List J) (s y : ℕ) :
    ∑ j ∈ (l.take s).toFinset, a j - ∑ j ∈ (l.take y).toFinset, a j ≤ max 0 ((s:ℝ) - y) := by
  rcases le_or_gt s y with hsy | hsy
  · have hsub : (l.take s).toFinset ⊆ (l.take y).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      have e : l.take s = (l.take y).take s := by
        rw [List.take_take, min_eq_left hsy]
      rw [e] at hx
      exact List.mem_of_mem_take hx
    have := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (ha j).1)
    have h0 : (0:ℝ) ≤ max 0 ((s:ℝ) - y) := le_max_left _ _
    linarith
  · set B := (l.take s).drop y with hB
    have e : l.take s = l.take y ++ B := by
      rw [hB]
      conv_lhs => rw [← List.take_append_drop y (l.take s)]
      rw [List.take_take, min_eq_left hsy.le]
    have hu : (l.take s).toFinset = (l.take y).toFinset ∪ B.toFinset := by
      rw [e, List.toFinset_append]
    have h1 : ∑ j ∈ (l.take s).toFinset, a j ≤
        ∑ j ∈ (l.take y).toFinset, a j + ∑ j ∈ B.toFinset, a j := by
      rw [hu]
      have := sum_union_inter (s₁ := (l.take y).toFinset) (s₂ := B.toFinset) (f := a)
      have h0 : 0 ≤ ∑ j ∈ (l.take y).toFinset ∩ B.toFinset, a j :=
        sum_nonneg fun j _ => (ha j).1
      linarith
    have h2 : ∑ j ∈ B.toFinset, a j ≤ (B.toFinset.card : ℝ) := by
      have := sum_le_sum (s := B.toFinset) (fun j _ => (ha j).2)
      simpa using this
    have h3 : B.toFinset.card ≤ s - y := by
      refine (List.toFinset_card_le B).trans ?_
      rw [hB, List.length_drop, List.length_take]
      omega
    have h4 : ((B.toFinset.card : ℕ) : ℝ) ≤ (s:ℝ) - y := by
      have : ((s - y : ℕ) : ℝ) = (s:ℝ) - y := by
        rw [Nat.cast_sub hsy.le]
      rw [← this]
      exact_mod_cast h3
    have := le_max_right (0:ℝ) ((s:ℝ) - y)
    linarith

/-- **The prefix coupling bound**: `E[F(U); N = s] ≤ P(N = s) (E F(U) + E(s − N)₊)` for
`F(U) = ∑_{j ∈ U} a_j`, `0 ≤ a ≤ 1`. -/
theorem coupling_layer (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) (a : J → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (s : ℕ) :
    Prefix.layer lam univ s (fun U => ∑ j ∈ U, a j) ≤
      Prefix.cnt lam univ s * (Prefix.E lam univ (fun U => ∑ j ∈ U, a j) +
        Prefix.E lam univ (fun U => max 0 ((s:ℝ) - U.card))) := by
  obtain ⟨ι, hι, w, ord, hw0, hw1, -, hlay⟩ := Prefix.coupling hq (univ : Finset J)
  set F : Finset J → ℝ := fun U => ∑ j ∈ U, a j with hF
  set G : ℕ → ℝ := fun y => ∑ i, w i * F ((ord i).take y).toFinset with hG
  set R := range ((univ : Finset J).card + 1) with hR
  have hs : Prefix.layer lam univ s F = Prefix.cnt lam univ s * G s := hlay s F
  have hE : Prefix.E lam univ F = ∑ y ∈ R, Prefix.cnt lam univ y * G y := by
    rw [Prefix.E_eq_layers]
    exact sum_congr rfl fun y _ => hlay y F
  have hE2 : Prefix.E lam univ (fun U => max 0 ((s:ℝ) - U.card)) =
      ∑ y ∈ R, Prefix.cnt lam univ y * max 0 ((s:ℝ) - y) := by
    rw [Prefix.E_eq_layers]
    refine sum_congr rfl fun y _ => ?_
    unfold Prefix.cnt Prefix.layer Prefix.E
    rw [sum_mul]
    refine sum_congr rfl fun U _ => ?_
    beta_reduce
    split_ifs with h
    · rw [h]; ring
    · ring
  have h1 : ∑ y ∈ R, Prefix.cnt lam univ y = 1 := by
    have := Prefix.E_one (q := lam) (univ : Finset J)
    rw [Prefix.E_eq_layers] at this
    exact this
  have hpt : ∀ y, G s - G y ≤ max 0 ((s:ℝ) - y) := by
    intro y
    have e : G s - G y = ∑ i, w i * (F ((ord i).take s).toFinset - F ((ord i).take y).toFinset) := by
      rw [hG]
      simp only [mul_sub, sum_sub_distrib]
    rw [e]
    calc ∑ i, w i * (F ((ord i).take s).toFinset - F ((ord i).take y).toFinset)
        ≤ ∑ i, w i * max 0 ((s:ℝ) - y) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (take_gap a ha (ord i) s y) (hw0 i)
      _ = max 0 ((s:ℝ) - y) := by rw [← sum_mul, hw1, one_mul]
  have hc0 : 0 ≤ Prefix.cnt lam univ s := Prefix.cnt_nonneg hq _ _
  rw [hs, hE, hE2]
  apply mul_le_mul_of_nonneg_left _ hc0
  have : G s = ∑ y ∈ R, Prefix.cnt lam univ y * G s := by rw [← sum_mul, h1, one_mul]
  rw [this, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have hcy := Prefix.cnt_nonneg hq (univ : Finset J) y
  nlinarith [mul_le_mul_of_nonneg_left (hpt y) hcy]

/-! ### `E(3 − N)₊ ≤ 5/4` for `E N ≥ 35/16` -/

theorem prefix_add (lam : J → ℝ) (T : Finset J) (f g : Finset J → ℝ) :
    Prefix.E lam T (fun U => f U + g U) = Prefix.E lam T f + Prefix.E lam T g := by
  unfold Prefix.E
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem prefix_sub (lam : J → ℝ) (T : Finset J) (f g : Finset J → ℝ) :
    Prefix.E lam T (fun U => f U - g U) = Prefix.E lam T f - Prefix.E lam T g := by
  unfold Prefix.E
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem prefix_mono (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) (T : Finset J)
    {f g : Finset J → ℝ} (h : ∀ U, f U ≤ g U) : Prefix.E lam T f ≤ Prefix.E lam T g :=
  sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (h U) (Prefix.wgt_nonneg hq T U)

theorem prefix_card (lam : J → ℝ) (T : Finset J) :
    Prefix.E lam T (fun U => (U.card : ℝ)) = ∑ j ∈ T, lam j := by
  induction T using Finset.induction_on with
  | empty => simp [Prefix.E_empty]
  | insert a T ha ih =>
    rw [Prefix.E_insert ha, sum_insert ha, ← ih]
    have e : Prefix.E lam T (fun U => ((insert a U).card : ℝ)) =
        Prefix.E lam T (fun U => (U.card : ℝ) + 1) :=
      Prefix.E_congr fun U hU => by
        rw [card_insert_of_notMem (fun h => ha (mem_powerset.mp hU h))]
        push_cast
        ring
    rw [e, prefix_add, Prefix.E_one]
    ring

theorem prefix_card_sq (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) :
    Prefix.E lam univ (fun U => (U.card : ℝ) ^ 2) ≤ (∑ j, lam j) + (∑ j, lam j) ^ 2 := by
  have e : Prefix.E lam univ (fun U => (U.card : ℝ) ^ 2) =
      Prefix.E lam univ (fun U => ∑ j, (if j ∈ U then (U.card : ℝ) else 0)) :=
    Prefix.E_congr fun U _ => by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, sq]
  rw [e, prefix_sum]
  have hj : ∀ j, Prefix.E lam univ (fun U => if j ∈ U then (U.card : ℝ) else 0) ≤
      lam j * (1 + ∑ k, lam k) := by
    intro j
    have hu : insert j (univ.erase j) = (univ : Finset J) := insert_erase (mem_univ j)
    have h1 := mark_insert lam (notMem_erase j (univ : Finset J)) (fun U => (U.card : ℝ))
    rw [hu] at h1
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (hq j).1
    have e2 : Prefix.E lam (univ.erase j) (fun U => ((insert j U).card : ℝ)) =
        Prefix.E lam (univ.erase j) (fun U => (U.card : ℝ) + 1) :=
      Prefix.E_congr fun U hU => by
        rw [card_insert_of_notMem
          (fun h => notMem_erase j (univ : Finset J) (mem_powerset.mp hU h))]
        push_cast
        ring
    rw [e2, prefix_add, prefix_card, Prefix.E_one]
    have : ∑ k ∈ univ.erase j, lam k ≤ ∑ k, lam k :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun k _ _ => (hq k).1)
    linarith
  calc ∑ j, Prefix.E lam univ (fun U => if j ∈ U then (U.card : ℝ) else 0)
      ≤ ∑ j, lam j * (1 + ∑ k, lam k) := sum_le_sum fun j _ => hj j
    _ = (∑ j, lam j) + (∑ j, lam j) ^ 2 := by rw [← sum_mul]; ring

/-- `E(3 − N)₊ ≤ 5/4` for `E N ≥ 35/16`, from `E N² ≤ M + M²`. -/
theorem short_mean (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1)
    (hM : 35/16 ≤ ∑ j, lam j) :
    Prefix.E lam univ (fun U => max 0 ((3:ℝ) - U.card)) ≤ 5/4 := by
  set M := ∑ j, lam j with hMdef
  set c : ℝ := M - 1/2 with hc
  have hc0 : 0 < c := by linarith
  have hpt : ∀ U : Finset J, max 0 ((3:ℝ) - U.card) ≤
      (3/2 + (9 + c^2)/(4*c)) + (-(1/2) - 3/(2*c)) * (U.card : ℝ) +
        1/(4*c) * (U.card : ℝ) ^ 2 := by
    intro U
    set X : ℝ := 3 - U.card with hX
    have e : (3/2 + (9 + c^2)/(4*c)) + (-(1/2) - 3/(2*c)) * (U.card : ℝ) +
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
  have hc1 : Prefix.E lam univ (fun _ => 3/2 + (9 + c^2)/(4*c)) = 3/2 + (9 + c^2)/(4*c) := by
    have := prefix_smul lam univ (3/2 + (9 + c^2)/(4*c)) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, Prefix.E_one, mul_one]
  rw [hc1, prefix_smul, prefix_smul, prefix_card] at h1
  have h2 := prefix_card_sq lam hq
  have hγ : 0 ≤ 1/(4*c) := by positivity
  have h3 : 1/(4*c) * Prefix.E lam univ (fun U => (U.card : ℝ) ^ 2) ≤ 1/(4*c) * (M + M^2) :=
    mul_le_mul_of_nonneg_left h2 hγ
  have key : (3/2 + (9 + c^2)/(4*c)) + (-(1/2) - 3/(2*c)) * M + 1/(4*c) * (M + M^2) - 5/4 =
      (35/4 - 4*M)/(4*c) := by
    have hM' : M = c + 1/2 := by rw [hc]; ring
    have hcne : c ≠ 0 := hc0.ne'
    rw [hM']
    field_simp
    ring
  have h4 : (35/4 - 4*M)/(4*c) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

/-! ### The mode: `P(N − Z_j = 2) ≥ P(N = 3)` when `E N ≤ 9/4` -/

/-- The binomial weight `C(m, y) x^y (1 − x)^{m − y}`. -/
def binW (m : ℕ) (x : ℝ) (y : ℕ) : ℝ := (m.choose y : ℝ) * x ^ y * (1 - x) ^ (m - y)

theorem binW_nonneg (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (y : ℕ) : 0 ≤ binW m x y := by
  unfold binW
  have : 0 ≤ 1 - x := by linarith
  positivity

theorem binW_big {m y : ℕ} (h : m < y) (x : ℝ) : binW m x y = 0 := by
  unfold binW
  rw [Nat.choose_eq_zero_of_lt h]
  simp

theorem binW_step {m v : ℕ} (hvm : v + 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : ((m:ℝ) + 1) * x ≤ v + 1) : binW m x (v + 1) ≤ binW m x v := by
  obtain ⟨r, rfl⟩ : ∃ r, m = v + 1 + r := ⟨m - (v + 1), by omega⟩
  have hc : ((v + 1 + r).choose (v + 1) : ℝ) * (v + 1) =
      ((v + 1 + r).choose v : ℝ) * (r + 1) := by
    have := Nat.choose_succ_right_eq (v + 1 + r) v
    have e : v + 1 + r - v = r + 1 := by omega
    rw [e] at this
    exact_mod_cast this
  unfold binW
  have e1 : v + 1 + r - (v + 1) = r := by omega
  have e2 : v + 1 + r - v = r + 1 := by omega
  rw [e1, e2]
  have hx' : 0 ≤ 1 - x := by linarith
  set A : ℝ := ((v + 1 + r).choose v : ℝ) * x ^ v * (1 - x) ^ r with hA
  have hA0 : 0 ≤ A := by positivity
  have hv : (0:ℝ) < v + 1 := by positivity
  push_cast at h
  have hlin : ((r:ℝ) + 1) * x ≤ (1 - x) * (v + 1) := by nlinarith
  refine le_of_mul_le_mul_right ?_ hv
  calc ((v + 1 + r).choose (v + 1) : ℝ) * x ^ (v + 1) * (1 - x) ^ r * (v + 1)
      = (((v + 1 + r).choose (v + 1) : ℝ) * (v + 1)) * x ^ (v + 1) * (1 - x) ^ r := by ring
    _ = A * ((r + 1) * x) := by rw [hc, hA]; ring
    _ ≤ A * ((1 - x) * (v + 1)) := mul_le_mul_of_nonneg_left hlin hA0
    _ = ((v + 1 + r).choose v : ℝ) * x ^ v * (1 - x) ^ (r + 1) * (v + 1) := by rw [hA]; ring

theorem binExp_ind (k m c : ℕ) (x : ℝ) :
    ∑ y ∈ range (m + 1), (if k + y = c then (1:ℝ) else 0) *
      ((m.choose y : ℝ) * x ^ y * (1 - x) ^ (m - y)) = if k ≤ c then binW m x (c - k) else 0 := by
  split_ifs with hk
  · have e : ∀ y, (k + y = c) ↔ (y = c - k) := fun y => by omega
    simp only [e, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [binW_big (by rw [mem_range] at hm; omega)]
  · refine sum_eq_zero fun y _ => ?_
    rw [if_neg (by omega), zero_mul]

/-- **The binomial case**: for `k + Bin(m, x)` of mean at most `9/4`,
`P(= 2) ≥ P(= 3)`. -/
theorem binExp_mode (k m : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hkm : (k:ℝ) + m * x ≤ 9/4) :
    0 ≤ BinomialLaw.binExp (fun n => (if n = 2 then (1:ℝ) else 0) - (if n = 3 then 1 else 0))
      k m x := by
  unfold BinomialLaw.binExp
  simp only [sub_mul, sum_sub_distrib, binExp_ind]
  have hmx : 0 ≤ (m:ℝ) * x := mul_nonneg (Nat.cast_nonneg m) hx0
  rcases (show k ≤ 2 ∨ k = 3 ∨ 4 ≤ k by omega) with hk | hk | hk
  · rw [if_pos hk, if_pos (by omega)]
    obtain ⟨v, hv⟩ : ∃ v, 3 - k = v + 1 := ⟨2 - k, by omega⟩
    have e2 : 2 - k = v := by omega
    have hv2 : v ≤ 2 := by omega
    have hkv : (k:ℝ) = 2 - v := by
      have : k + v = 2 := by omega
      have : (k:ℝ) + v = 2 := by exact_mod_cast this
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

theorem prefix_zero_trial (lam : J → ℝ) {j : J} {T : Finset J} (hj : j ∉ T)
    (G : Finset J → ℝ) :
    Prefix.E (Function.update lam j 0) (insert j T) G = Prefix.E lam T G := by
  rw [Prefix.E_insert hj, Function.update_self, sub_zero, one_mul, zero_mul, add_zero]
  unfold Prefix.E Prefix.wgt
  refine sum_congr rfl fun U hU => ?_
  have hU := mem_powerset.mp hU
  congr 2
  · exact prod_congr rfl fun i hi =>
      Function.update_of_ne (fun h => hj (by rw [← h]; exact hU hi)) _ _
  · exact prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (fun h => hj (by rw [← h]; exact (mem_sdiff.mp hi).1)) _ _]

/-- **The mode** (Draft: "`N − Z_j` is at least as likely at `s − 1` as at `s`", `s = 3`):
if `E N ≤ 9/4` then `P(N = 3) ≤ P(N − Z_j = 2)`. -/
theorem mode_three (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) (j : J)
    (hM : ∑ k, lam k ≤ 9/4) :
    Prefix.cnt lam univ 3 ≤ Prefix.cnt lam (univ.erase j) 2 := by
  have hu : insert j (univ.erase j) = (univ : Finset J) := insert_erase (mem_univ j)
  have hj := notMem_erase j (univ : Finset J)
  have hc3 : Prefix.cnt lam univ 3 = (1 - lam j) * Prefix.cnt lam (univ.erase j) 3 +
      lam j * Prefix.cnt lam (univ.erase j) 2 := by
    have := Prefix.cnt_insert_succ (q := lam) hj 2
    rw [hu] at this
    exact this
  rw [hc3]
  suffices h : Prefix.cnt lam (univ.erase j) 3 ≤ Prefix.cnt lam (univ.erase j) 2 by
    have h0 := hq j
    nlinarith [Prefix.cnt_nonneg hq (univ.erase j) 2]
  set lam' := Function.update lam j 0 with hlam'
  have hq' : ∀ k, lam' k ∈ Set.Icc (0:ℝ) 1 := by
    intro k
    rcases eq_or_ne k j with rfl | hk
    · rw [hlam', Function.update_self]; exact ⟨le_rfl, zero_le_one⟩
    · rw [hlam', Function.update_of_ne hk]; exact hq k
  have hsum : ∑ k, lam' k ≤ 9/4 := by
    refine le_trans (sum_le_sum fun k _ => ?_) hM
    rcases eq_or_ne k j with rfl | hk
    · rw [hlam', Function.update_self]; exact (hq k).1
    · rw [hlam', Function.update_of_ne hk]
  set g : ℕ → ℝ := fun n => (if n = 2 then (1:ℝ) else 0) - (if n = 3 then 1 else 0) with hg
  have hE : Prefix.cnt lam (univ.erase j) 2 - Prefix.cnt lam (univ.erase j) 3 =
      TSPGap.Bernoulli.expect g lam' := by
    unfold Prefix.cnt Prefix.layer
    rw [← prefix_sub]
    have := prefix_zero_trial lam hj (fun U => g U.card)
    rw [hu] at this
    rw [TSPGap.Bernoulli.expect_def]
    have e2 : Prefix.E lam (univ.erase j)
        (fun U => (if U.card = 2 then (1:ℝ) else 0) - (if U.card = 3 then 1 else 0)) =
        Prefix.E lam (univ.erase j) (fun U => g U.card) := rfl
    rw [e2, ← this]
    unfold Prefix.E
    rw [powerset_univ]
    exact sum_congr rfl fun t _ => mul_comm _ _
  have hnn := BinomialLaw.expect_nonneg_of_binomial g lam' hq'
    (fun k m x h0 h1 hk => binExp_mode k m x h0 h1 (by rw [hk]; exact hsum))
  linarith

/-- The first derivative formula split by trials:
`E[F(U) φ(N)] = ∑_j a_j λ_j E_{univ∖j} φ(N + 1)`. -/
theorem mark_split (lam : J → ℝ) (a : J → ℝ) (φ : ℕ → ℝ) :
    Prefix.E lam univ (fun U => (∑ j ∈ U, a j) * φ U.card) =
      ∑ j, a j * (lam j * Prefix.E lam (univ.erase j) (fun U => φ (U.card + 1))) := by
  have e : ∀ U : Finset J, (∑ j ∈ U, a j) * φ U.card =
      ∑ j, a j * (if j ∈ U then φ U.card else 0) := by
    intro U
    rw [sum_mul]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [Prefix.E_congr (fun U _ => e U), prefix_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [prefix_smul]
  congr 1
  have hu : insert j (univ.erase j) = (univ : Finset J) := insert_erase (mem_univ j)
  have h1 := mark_insert lam (notMem_erase j (univ : Finset J)) (fun U => φ U.card)
  rw [hu] at h1
  rw [h1]
  congr 1
  refine Prefix.E_congr fun U hU => ?_
  have : j ∉ U := fun h => notMem_erase j (univ : Finset J) (mem_powerset.mp hU h)
  rw [card_insert_of_notMem this]

end trials

section law
variable {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]

/-- **The three-exit mean bound** (Draft lines 1245–1264): for a determinantal law with an
orthogonal diagonalization on the designated exits and `μ_i ≤ a_i`,
`E[N_i; N = 3] ≤ P(N = 3) · (3 − (min(M, 1.75) − a_i)₊)` (`Single.three`), `M = ∑_i μ_i`. -/
theorem three_layer_mean {I : Type} [DecidableEq I] (q : Law Ω) (S : Finset I)
    (N : Ω → I → ℕ) (X : Ω → Finset E) (K : Matrix E E ℝ) (hdet : Determinantal q X K)
    (Sx : Finset E) (C : I → Finset E) (hC : ∀ i ∈ S, C i ⊆ Sx)
    (hdisj : (S : Set I).PairwiseDisjoint C) (hcover : Sx = S.biUnion C)
    (hcount : ∀ w, ∀ i ∈ S, N w i = (X w ∩ C i).card)
    (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1)
    (hV : Vᵀ * V = 1) (hK : sub K Sx = V * diagonal lam * Vᵀ) (a : I → ℝ)
    (ha : ∀ i ∈ S, q.avg (fun w => (N w i : ℝ)) ≤ a i) :
    ∀ i ∈ S, q.avg (fun w => if (∑ k ∈ S, N w k) = 3 then (N w i : ℝ) else 0) ≤
      q.avg (fun w => if (∑ k ∈ S, N w k) = 3 then (1:ℝ) else 0) *
        Single.three (∑ k ∈ S, q.avg (fun w => (N w k : ℝ))) (a i) := by
  intro i hi
  have hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1 := fun j => hl j
  have hsum : ∀ w, ∑ k ∈ S, N w k = (X w ∩ Sx).card := by
    intro w
    rw [hcover, inter_biUnion, card_biUnion]
    · exact sum_congr rfl fun k hk => hcount w k hk
    · intro k hk l hl' hkl
      exact Disjoint.mono inter_subset_right inter_subset_right (hdisj hk hl' hkl)
  set A : I → Sx → ℝ := fun k j => ∑ s ∈ childIn Sx (C k), V s j ^ 2 with hA
  have hcol : ∀ j, ∑ s, V s j ^ 2 = 1 := by
    intro j
    have := congrFun (congrFun hV j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
    rw [← this]
    exact sum_congr rfl fun s _ => by ring
  have hA01 : ∀ k j, 0 ≤ A k j ∧ A k j ≤ 1 := by
    intro k j
    refine ⟨sum_nonneg fun s _ => sq_nonneg _, ?_⟩
    rw [← hcol j]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => sq_nonneg _)
  -- the first formula for every child, in success-set form
  have hfirst : ∀ k ∈ S, ∀ φ : ℕ → ℝ, q.avg (fun w => (N w k : ℝ) * φ (∑ l ∈ S, N w l)) =
      Prefix.E lam univ (fun U => (∑ j ∈ U, A k j) * φ U.card) := by
    intro k hk φ
    have h1 := first_formula hdet Sx V lam hl hV hK (childIn Sx (C k)) φ
    rw [childIn_map (hC k hk)] at h1
    rw [← mark_sum lam hl (A k) φ, ← h1]
    congr 1
    funext w
    rw [hcount w k hk, hsum w]
  -- the law of the designated count
  have hlaw : ∀ φ : ℕ → ℝ, q.avg (fun w => φ (∑ l ∈ S, N w l)) =
      Prefix.E lam univ (fun U => φ U.card) := by
    intro φ
    have e : (fun w => φ (∑ l ∈ S, N w l)) = fun w => φ (X w ∩ Sx).card :=
      funext fun w => by rw [hsum w]
    rw [e, BinomialLaw.avg_eq_expect lam (count_spectral hdet Sx V lam hV hK) φ,
      TSPGap.Bernoulli.expect_def]
    unfold Prefix.E
    rw [powerset_univ]
    exact sum_congr rfl fun t _ => mul_comm _ _
  set M := ∑ k ∈ S, q.avg (fun w => (N w k : ℝ)) with hMdef
  have hM : M = ∑ j, lam j := by
    rw [hMdef, ← q.avg_sum S (fun k w => (N w k : ℝ))]
    have e : (fun w => ∑ k ∈ S, (N w k : ℝ)) = fun w => (((∑ l ∈ S, N w l : ℕ)) : ℝ) :=
      funext fun w => by rw [Nat.cast_sum]
    rw [e, hlaw (fun n => (n : ℝ)), prefix_card]
  set π := q.avg (fun w => if (∑ k ∈ S, N w k) = 3 then (1:ℝ) else 0) with hπdef
  have hπ : π = Prefix.cnt lam univ 3 := by
    rw [hπdef, hlaw (fun n => if n = 3 then (1:ℝ) else 0)]
    rfl
  have hπ0 : 0 ≤ π := by rw [hπ]; exact Prefix.cnt_nonneg hq _ _
  -- the layer of child `k`
  have hlayer : ∀ k ∈ S, q.avg (fun w => if (∑ l ∈ S, N w l) = 3 then (N w k : ℝ) else 0) =
      Prefix.E lam univ (fun U => (∑ j ∈ U, A k j) * (if U.card = 3 then (1:ℝ) else 0)) := by
    intro k hk
    rw [← hfirst k hk (fun n => if n = 3 then (1:ℝ) else 0)]
    congr 1
    funext w
    split_ifs <;> ring
  have hmean : ∀ k ∈ S, q.avg (fun w => (N w k : ℝ)) =
      Prefix.E lam univ (fun U => ∑ j ∈ U, A k j) := by
    intro k hk
    have := hfirst k hk (fun _ => 1)
    simp only [mul_one] at this
    exact this
  -- a child count is at most the total
  have hle3 : q.avg (fun w => if (∑ k ∈ S, N w k) = 3 then (N w i : ℝ) else 0) ≤ 3 * π := by
    rw [hπdef, ← q.avg_smul]
    refine q.avg_mono fun w => ?_
    split_ifs with h
    · have : N w i ≤ ∑ k ∈ S, N w k := single_le_sum (fun _ _ => Nat.zero_le _) hi
      rw [h] at this
      have : (N w i : ℝ) ≤ 3 := by exact_mod_cast this
      linarith
    · simp
  unfold Single.three
  by_cases h1 : min M 1.75 ≤ a i
  · rw [max_eq_left (by linarith)]
    linarith
  · rw [max_eq_right (by linarith)]
    push Not at h1
    by_cases h2 : M ≤ 9/4
    · -- every child gains at least its mean on the layer
      have hgain : ∀ k ∈ S, π * q.avg (fun w => (N w k : ℝ)) ≤
          q.avg (fun w => if (∑ l ∈ S, N w l) = 3 then (N w k : ℝ) else 0) := by
        intro k hk
        rw [hlayer k hk, hmean k hk]
        have e1 : Prefix.E lam univ (fun U => ∑ j ∈ U, A k j) =
            Prefix.E lam univ (fun U => (∑ j ∈ U, A k j) * (fun _ => (1:ℝ)) U.card) :=
          Prefix.E_congr fun U _ => by simp
        rw [e1, mark_split lam (A k) (fun _ => (1:ℝ)),
          mark_split lam (A k) (fun n => if n = 3 then (1:ℝ) else 0), mul_sum]
        refine sum_le_sum fun j _ => ?_
        have hc2 : Prefix.E lam (univ.erase j)
            (fun U => if U.card + 1 = 3 then (1:ℝ) else 0) =
            Prefix.cnt lam (univ.erase j) 2 := by
          unfold Prefix.cnt Prefix.layer
          refine Prefix.E_congr fun U _ => ?_
          by_cases hU : U.card = 2
          · simp [hU]
          · have : U.card + 1 ≠ 3 := by omega
            simp [hU, this]
        have h1' : Prefix.E lam (univ.erase j) (fun _ => (1:ℝ)) = 1 :=
          Prefix.E_one (q := lam) _
        rw [hc2, h1']
        have hmode := mode_three lam hq j (by rw [← hM]; exact h2)
        rw [← hπ] at hmode
        have hA0 := (hA01 k j).1
        have hl0 := (hq j).1
        have := mul_nonneg hA0 hl0
        nlinarith
      have htot : ∑ k ∈ S, q.avg (fun w => if (∑ l ∈ S, N w l) = 3 then (N w k : ℝ) else 0) =
          3 * π := by
        rw [← q.avg_sum, hπdef, ← q.avg_smul]
        congr 1
        funext w
        split_ifs with h
        · rw [← Nat.cast_sum, h]; norm_num
        · simp
      have hrest := sum_le_sum (s := S.erase i) (fun k hk => hgain k (mem_of_mem_erase hk))
      rw [← mul_sum] at hrest
      have hsplit1 := add_sum_erase S (fun k => q.avg (fun w =>
        if (∑ l ∈ S, N w l) = 3 then (N w k : ℝ) else 0)) hi
      have hsplit2 := add_sum_erase S (fun k => q.avg (fun w => (N w k : ℝ))) hi
      rw [htot] at hsplit1
      have hμi := ha i hi
      have hmin : min M 1.75 ≤ M := min_le_left _ _
      nlinarith
    · -- the prefix coupling
      push Not at h2
      have hmin : min M 1.75 = 1.75 := min_eq_right (by linarith)
      rw [hmin]
      have hc := coupling_layer lam hq (A i) (hA01 i) 3
      have hs := short_mean lam hq (by rw [← hM]; linarith)
      have hlay : q.avg (fun w => if (∑ k ∈ S, N w k) = 3 then (N w i : ℝ) else 0) =
          Prefix.layer lam univ 3 (fun U => ∑ j ∈ U, A i j) := by
        rw [hlayer i hi]
        unfold Prefix.layer
        refine Prefix.E_congr fun U _ => ?_
        split_ifs <;> ring
      rw [hlay]
      rw [← hπ, ← hmean i hi] at hc
      have hμi := ha i hi
      push_cast at hc hs ⊢
      nlinarith [mul_le_mul_of_nonneg_left hμi hπ0, mul_le_mul_of_nonneg_left hs hπ0]

end law

end Reservations.Exterior.Spectral
