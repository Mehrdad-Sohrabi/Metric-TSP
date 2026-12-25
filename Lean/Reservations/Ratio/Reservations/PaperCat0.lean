import Reservations.PaperGainsB

/-!
# Category 0 (Draft 8501–8524), part 1: the estimate `D` and the reduction to `E(F(a) | I_t = 1)`

For a single mark `h_j = p + a` with `p = v_{q.k}(q.c)` (the paper's index `i`) and
`a = v_{q.i}(q.b)` (the paper's `k`), the paper writes `W = F(p) + F(a) - 3 F(p) F(a)` and, for a
witness `s` of `h_i` at an index `t > k`, the explicit lower estimate `D` of the acceptance of `p`
(one minus the union bound of Lemma sig:accept). Then `D ≤ 1 - S_s`, `S_p D ≤ F(p)`, and

  `W ≥ S_p D + (1 - 3 S_p) F(a) + S_p S_s F(a)`        (Draft 8508–8510, checked at `F(a) = 0, 1`).

Proved here:

* `cat0_algP`: the pointwise inequality, by cases;
* `dexP` (the estimate `D` for a union-bound event `V`), `dex_fallsP` (`S_p D ≤ F(p)`),
  `dex_meanP` (its mean: `S/2 - E[I_i Σ_s 1_V] - testCost`);
* `cat0_sumP`: the inequality summed over the designation coins, with the coin averages
  (`Σ_s S_p F(a) = I_i massR(a)/2`, `Σ_s S_p S_s F(a) = I_i I_t massR(a)/4`);
* `cat0_ruleP`: for one rule, if the union bound of `p` costs at most `17 S/64`,
  `gainR j ≥ 15/128 + pickedR(a)/4 + E[I_t massR(a)]/(8 S)` (fresh bit `m` for `I_i`);
* `cat0_mixP`: the same averaged over the optional coins, and `cat0_boundP`: `155/1024` from
  `AcceptBound` for `a` and `E[I_t massR(a)] ≥ 5 S/128`, i.e. `E(F(a) | I_t = 1) ≥ 5/64`;
* `cat0_excP`: the exceptional alternative: if `top(h_t) = k`, the bit `k` is fresh for `F(a)`
  and `E[I_t massR(a)] = E massR(a)/2` (`15/128` conditionally).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

/-- Checking `F(a) = 0, 1` (Draft 8508–8510). -/
theorem cat0_algP {Fp Fa Sp Ss Dv : ℝ} (hFp : Fp = 0 ∨ Fp = 1) (hFa : Fa = 0 ∨ Fa = 1)
    (hSp : Sp = 0 ∨ Sp = 1) (h1 : Fp ≤ Sp) (h2 : Sp * Dv ≤ Fp) (h3 : Dv + Ss ≤ 1) :
    Sp * Dv + (1 - 3 * Sp) * Fa + Sp * Ss * Fa ≤ Fp + Fa - 3 * Fp * Fa := by
  rcases hFa with rfl|rfl
  · simp only [mul_zero, add_zero, sub_zero]
    exact h2
  · rcases hSp with rfl|rfl
    · have hp : Fp = 0 := by
        rcases hFp with h|h
        · exact h
        · rw [h] at h1; norm_num at h1
      subst hp
      norm_num
    · rcases hFp with rfl|rfl <;> linarith

theorem ind01P (P : Prop) : ind P = 0 ∨ ind P = 1 := by
  unfold ind; split <;> simp

theorem miss_ind01P (a : A) (x : Mask A) (P : Prop) :
    miss a x * ind P = 0 ∨ miss a x * ind P = 1 := by
  unfold miss ind; split_ifs <;> simp

/-- The explicit lower estimate of the acceptance of `v_j(b)` (Draft 8504–8507): one minus the
union bound `V` of the witness designations and of the extra exclusion bounds of the tests. -/
def dexP (T : PaperTests J A) (V : Mask A → (J → Bool) → Prop) (j : J) (b : Bool)
    (x : Mask A) (s : J → Bool) : ℝ :=
  1 - ind (V x s) - ∑ c ∈ T.opp j b, ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
    D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬V x s)

theorem dex_flipP (T : PaperTests J A) (V : Mask A → (J → Bool) → Prop) (j : J) (b : Bool)
    (hVf : ∀ x s, V x (flip j s) ↔ V x s) (x : Mask A) (s : J → Bool) :
    D.dexP T V j b x (flip j s) = D.dexP T V j b x s := by
  simp only [dexP, LR, D.flip_runR, hVf]

/-- `D ≤ 1 - 1_V`. -/
theorem dex_le_notP (T : PaperTests J A) (V : Mask A → (J → Bool) → Prop) (j : J) (b : Bool)
    (x : Mask A) (s : J → Bool) : D.dexP T V j b x s ≤ 1 - ind (V x s) := by
  unfold dexP
  have := sum_nonneg fun c (_ : c ∈ T.opp j b) => ind_nonneg ((D.mark j + c ∈
    D.LR (D.paperRule T) x s (D.ht j) ∧ D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬V x s)
  linarith only [this]

/-- `S_p D ≤ F(p)` (Draft 8506). -/
theorem dex_fallsP (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    (j : J) (b : Bool) {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark j = D.value mo bu + D.value qo ba) (hwit : T.wit j b = ∅)
    (hexcl : ∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S))
    (V : Mask A → (J → Bool) → Prop)
    (hV : ∀ x s, (x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba) → V x s)
    (x : Mask A) (s : J → Bool) :
    miss (D.mark j) x * ind (s j = b) * D.dexP T V j b x s ≤
      ind (D.FallsR (D.paperRule T) x s (D.value j b)) := by
  have hE := D.excl_designP T Δ hopp j b hqm hrep hwit hexcl V hV x s
  have hD : D.dexP T V j b x s ≤ 1 - ind (D.ExclAt (D.paperRule T) x s j b) := by
    unfold dexP; linarith only [hE]
  by_cases hs : s j = b
  · have hiff : D.FallsR (D.paperRule T) x s (D.value j b) ↔
        D.AllowedAt (D.paperRule T) x s j b := by
      rw [D.slotR_iff]
      unfold AllowedR AllowedAt
      rw [hs]
      tauto
    have hF : ind (D.FallsR (D.paperRule T) x s (D.value j b)) =
        ind (D.AllowedAt (D.paperRule T) x s j b) := by
      unfold ind; rw [if_congr hiff rfl rfl]
    rw [hF, D.ind_allowedAt, show ind (s j = b) = 1 by simp [ind, hs], mul_one]
    have := mul_le_mul_of_nonneg_left hD (miss_bounds (D.mark j) x).1
    linarith only [this]
  · rw [show ind (s j = b) = 0 from ind_zeroP hs, mul_zero, zero_mul]
    exact ind_nonneg _

variable [Fintype J]

/-- The test part of the union bound: `Σ_c E[I_j Σ_s 1{test c fails outside V}]`. -/
def testCostP (T : PaperTests J A) (V : Mask A → (J → Bool) → Prop) (j : J) (b : Bool) : ℝ :=
  ∑ c ∈ T.opp j b, D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
    ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
      D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬V x s))

/-- The mean of `I_j Σ_s D`. -/
theorem dex_meanP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (V : Mask A → (J → Bool) → Prop) (j : J) (b : Bool) :
    D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool, D.dexP T V j b x s) =
      samples J / 2 - D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool, ind (V x s)) -
        D.testCostP T V j b := by
  have h1 : ∑ _s : J → Bool, (1:ℝ) = samples J := by
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, samples]
  have hpt : ∀ x, miss (D.mark j) x * ∑ s : J → Bool, D.dexP T V j b x s =
      miss (D.mark j) x * samples J - miss (D.mark j) x * ∑ s : J → Bool, ind (V x s) -
      ∑ c ∈ T.opp j b, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + c ∈ D.LR (D.paperRule T) x s (D.ht j) ∧
          D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧ ¬V x s) := by
    intro x
    have h2 : ∑ s : J → Bool, D.dexP T V j b x s = samples J - ∑ s : J → Bool, ind (V x s) -
        ∑ c ∈ T.opp j b, ∑ s : J → Bool, ind ((D.mark j + c ∈
          D.LR (D.paperRule T) x s (D.ht j) ∧ D.mark j ∉ D.LR (D.paperRule T) x s (D.ht j)) ∧
            ¬V x s) := by
      unfold dexP
      rw [sum_sub_distrib, sum_sub_distrib, h1, sum_comm]
    rw [h2, mul_sub, mul_sub, ← mul_sum]
  rw [funext hpt, D.E_sub, D.E_sub, D.E_mul', D.miss_mean, D.fair_mark hh complete j, D.E_sum]
  unfold testCostP
  ring

/-- `Σ_s 1{s_j = b} D = Σ_s D / 2`. -/
theorem dex_coinP (T : PaperTests J A) (V : Mask A → (J → Bool) → Prop) (j : J) (b : Bool)
    (hVf : ∀ x s, V x (flip j s) ↔ V x s) (x : Mask A) :
    ∑ s : J → Bool, ind (s j = b) * D.dexP T V j b x s =
      (∑ s : J → Bool, D.dexP T V j b x s) / 2 :=
  coin_avgP j b _ (fun s => D.dex_flipP T V j b hVf x s)

/-- The pointwise inequality summed over the designation coins (Draft 8508–8511). -/
theorem cat0_sumP (T : PaperTests J A) (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    {j : J} (q : D.SinglePair j) {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark q.k = D.value mo bu + D.value qo ba) (hwit : T.wit q.k q.c = ∅)
    (hexcl : ∀ S ∈ T.excl q.k, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark q.k + D.value mo true ∈ S))
    (V : Mask A → (J → Bool) → Prop)
    (hV : ∀ x s, (x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba) → V x s)
    (hVf : ∀ x s, V x (flip q.k s) ↔ V x s)
    {t : J} {e : Bool} (hte : (t = mo ∧ e = bu) ∨ (t = qo ∧ e = ba))
    (hkt : D.ht q.i < D.ht t) (htk : t ≠ q.k) (x : Mask A) :
    miss (D.mark q.k) x * (∑ s : J → Bool, D.dexP T V q.k q.c x s) / 2 +
        D.massR (D.paperRule T) x (D.value q.i q.b) -
        3 * (miss (D.mark q.k) x * D.massR (D.paperRule T) x (D.value q.i q.b)) / 2 +
        miss (D.mark q.k) x * (miss (D.mark t) x * D.massR (D.paperRule T) x (D.value q.i q.b)) / 4
      ≤ D.massR (D.paperRule T) x (D.value q.k q.c) + D.massR (D.paperRule T) x (D.value q.i q.b)
        - 3 * D.massR (D.paperRule T) x (D.mark j) := by
  set ok := D.paperRule T
  set a := D.value q.i q.b
  set p := D.value q.k q.c
  have hba : D.Below (D.ht q.k) a := fun l hl => (D.top q.i q.b).1 l (by have := q.earlier; omega)
  have hbt : D.Below (D.ht t) a := fun l hl => (D.top q.i q.b).1 l (by omega)
  have hpt : ∀ s : J → Bool,
      miss (D.mark q.k) x * ind (s q.k = q.c) * D.dexP T V q.k q.c x s +
        (1 - 3 * (miss (D.mark q.k) x * ind (s q.k = q.c))) * ind (D.FallsR ok x s a) +
        miss (D.mark q.k) x * ind (s q.k = q.c) * (miss (D.mark t) x * ind (s t = e)) *
          ind (D.FallsR ok x s a) ≤
      ind (D.FallsR ok x s p) + ind (D.FallsR ok x s a) -
        3 * ind (D.FallsR ok x s p) * ind (D.FallsR ok x s a) := by
    intro s
    refine cat0_algP (ind01P _) (ind01P _) (miss_ind01P _ _ _) ?_ ?_ ?_
    · by_cases hF : D.FallsR ok x s p
      · have h' := (D.slotR_iff ok x s q.k q.c).mp hF
        have e1 : miss (D.mark q.k) x * ind (s q.k = q.c) = 1 := by
          simp [miss, ind, h'.1.1, h'.2]
        rw [e1]; exact ind_le_one _
      · rw [ind_zeroP hF]
        exact mul_nonneg (miss_bounds _ x).1 (ind_nonneg _)
    · exact D.dex_fallsP T Δ (by exact hopp) q.k q.c hqm hrep hwit hexcl V hV x s
    · have h1 := D.dex_le_notP T V q.k q.c x s
      have h2 : miss (D.mark t) x * ind (s t = e) ≤ ind (V x s) := by
        by_cases hd : x (D.mark t) = 0 ∧ s t = e
        · have hv : V x s := by
            apply hV
            rcases hte with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
            · exact Or.inl hd
            · exact Or.inr hd
          rw [show ind (V x s) = 1 by simp [ind, hv]]
          calc miss (D.mark t) x * ind (s t = e) ≤ 1 * 1 :=
                mul_le_mul (miss_bounds _ x).2 (ind_le_one _) (ind_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · have : miss (D.mark t) x * ind (s t = e) = 0 := by
            by_cases h1 : x (D.mark t) = 0
            · have h2 : ¬s t = e := fun h2 => hd ⟨h1, h2⟩
              simp [ind, h2]
            · simp [miss, ind, h1]
          rw [this]; exact ind_nonneg _
      linarith only [h1, h2]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hpt s
  have eA : ∑ s : J → Bool, miss (D.mark q.k) x * ind (s q.k = q.c) * D.dexP T V q.k q.c x s =
      miss (D.mark q.k) x * (∑ s : J → Bool, D.dexP T V q.k q.c x s) / 2 := by
    calc ∑ s : J → Bool, miss (D.mark q.k) x * ind (s q.k = q.c) * D.dexP T V q.k q.c x s
        = miss (D.mark q.k) x * ∑ s : J → Bool, ind (s q.k = q.c) * D.dexP T V q.k q.c x s := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ = miss (D.mark q.k) x * ((∑ s : J → Bool, D.dexP T V q.k q.c x s) / 2) := by
          rw [D.dex_coinP T V q.k q.c hVf x]
      _ = _ := by ring
  have hGa : ∀ s, (fun s => ind (D.FallsR ok x s a)) (flip q.k s) =
      (fun s => ind (D.FallsR ok x s a)) s := fun s => by
    simp only [D.flip_lowerR ok x s q.k hba]
  have eB : ∑ s : J → Bool, (1 - 3 * (miss (D.mark q.k) x * ind (s q.k = q.c))) *
        ind (D.FallsR ok x s a) =
      D.massR ok x a - 3 * (miss (D.mark q.k) x * D.massR ok x a) / 2 := by
    calc ∑ s : J → Bool, (1 - 3 * (miss (D.mark q.k) x * ind (s q.k = q.c))) *
          ind (D.FallsR ok x s a)
        = ∑ s : J → Bool, ind (D.FallsR ok x s a) - 3 * miss (D.mark q.k) x *
            ∑ s : J → Bool, ind (s q.k = q.c) * ind (D.FallsR ok x s a) := by
          rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
      _ = D.massR ok x a - 3 * miss (D.mark q.k) x * (D.massR ok x a / 2) := by
          rw [coin_avgP q.k q.c (fun s => ind (D.FallsR ok x s a)) hGa]
          rfl
      _ = _ := by ring
  have hGt : ∀ s, (fun s => ind (s t = e) * ind (D.FallsR ok x s a)) (flip q.k s) =
      (fun s => ind (s t = e) * ind (D.FallsR ok x s a)) s := fun s => by
    have hf : (flip q.k s) t = s t := by simp [flip, htk]
    simp only [hf, D.flip_lowerR ok x s q.k hba]
  have hGa' : ∀ s, (fun s => ind (D.FallsR ok x s a)) (flip t s) =
      (fun s => ind (D.FallsR ok x s a)) s := fun s => by
    simp only [D.flip_lowerR ok x s t hbt]
  have eC : ∑ s : J → Bool, miss (D.mark q.k) x * ind (s q.k = q.c) *
        (miss (D.mark t) x * ind (s t = e)) * ind (D.FallsR ok x s a) =
      miss (D.mark q.k) x * (miss (D.mark t) x * D.massR ok x a) / 4 := by
    calc ∑ s : J → Bool, miss (D.mark q.k) x * ind (s q.k = q.c) *
          (miss (D.mark t) x * ind (s t = e)) * ind (D.FallsR ok x s a)
        = miss (D.mark q.k) x * miss (D.mark t) x * ∑ s : J → Bool, ind (s q.k = q.c) *
            (ind (s t = e) * ind (D.FallsR ok x s a)) := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ = miss (D.mark q.k) x * miss (D.mark t) x * ((∑ s : J → Bool, ind (s t = e) *
            ind (D.FallsR ok x s a)) / 2) := by
          rw [coin_avgP q.k q.c (fun s => ind (s t = e) * ind (D.FallsR ok x s a)) hGt]
      _ = miss (D.mark q.k) x * miss (D.mark t) x * (D.massR ok x a / 2 / 2) := by
          rw [coin_avgP t e (fun s => ind (D.FallsR ok x s a)) hGa']
          rfl
      _ = _ := by ring
  have hr : D.value q.k q.c + D.value q.i q.b ∈ Δ.H := by
    rw [← q.pair.trans (add_comm _ _)]; exact Δ.marks j
  have eR : ∑ s : J → Bool, (ind (D.FallsR ok x s p) + ind (D.FallsR ok x s a) -
        3 * ind (D.FallsR ok x s p) * ind (D.FallsR ok x s a)) =
      D.massR ok x p + D.massR ok x a - 3 * D.massR ok x (D.mark j) := by
    have hm : ∀ s, ind (D.FallsR ok x s (D.mark j)) =
        ind (D.FallsR ok x s p) * ind (D.FallsR ok x s a) := by
      intro s
      rw [q.pair.trans (add_comm _ _), D.productM x s Δ T hopp q.c q.b q.earlier hr, ind_and]
    simp only [massR, sum_add_distrib, sum_sub_distrib, hm, mul_sum, mul_assoc]
  rw [sum_add_distrib, sum_add_distrib, eA, eB, eC, eR] at hsum
  linarith only [hsum]

/-- The union bound of `p = v_j(b)` for one rule: the shapes used by `excl_designP` and an event
`V` containing the witness designations of `h_j = v_mo(bu) + v_qo(ba)`, not seeing the coin of `j`,
of total cost at most `17 S/64` (conditionally `17/32`, Lemma sig:accept). -/
def PSideP (T : PaperTests J A) (j : J) (b : Bool) (mo qo : J) (bu ba : Bool) : Prop :=
  T.wit j b = ∅ ∧
  (∀ S ∈ T.excl j, D.value mo bu ∈ S ∨ D.value qo ba ∈ S ∨
      (D.mark mo ∈ S ∧ D.mark j + D.value mo true ∈ S)) ∧
  ∃ V : Mask A → (J → Bool) → Prop,
    (∀ x s, (x (D.mark mo) = 0 ∧ s mo = bu) ∨ (x (D.mark qo) = 0 ∧ s qo = ba) → V x s) ∧
    (∀ x s, V x (flip j s) ↔ V x s) ∧
    D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool, ind (V x s)) +
      D.testCostP T V j b ≤ 17 * samples J / 64

/-- **The reduction for one rule** (Draft 8501–8512): with the witnesses `{p}, {a}` among the
exclusions of `R_j`, the union bound of `p` of cost `17 S/64`, and a witness `s = v_t(e)` of
`h_i = v_mo(bu) + v_qo(ba)` at an index `t > k`,
`gainR j ≥ 15/128 + pickedR(a)/4 + E[I_t massR(a)]/(8 S)`. -/
theorem cat0_ruleP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (q : D.SinglePair j)
    (hu : ({D.value q.k q.c} : Finset A) ∈ T.excl j)
    (hA : ({D.value q.i q.b} : Finset A) ∈ T.excl j)
    {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark q.k = D.value mo bu + D.value qo ba) (hP : D.PSideP T q.k q.c mo qo bu ba)
    {t : J} {e : Bool} (hte : (t = mo ∧ e = bu) ∨ (t = qo ∧ e = ba))
    (hkt : D.ht q.i < D.ht t) :
    15/128 + D.pickedR (D.paperRule T) q.i q.b / 4 +
      D.E 0 (fun x => miss (D.mark t) x * D.massR (D.paperRule T) x (D.value q.i q.b)) /
        (8 * samples J) ≤ D.gainR (D.paperRule T) j := by
  obtain ⟨hwit,hexcl,V,hV,hVf,hB⟩ := hP
  have hS := samples_pos (J := J)
  have htk : D.Top (D.ht mo) (D.mark q.k) := D.repr_top bu ba hqm hrep
  have hmk : D.ht mo < D.ht q.k := D.lower_top htk (D.mark_lower q.k)
  have hmn : D.ht mo < D.n := lt_trans hmk (D.bound q.k)
  have htm : D.ht t ≤ D.ht mo := by
    rcases hte with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact le_rfl
    · exact hqm.le
  have htq : t ≠ q.k := fun h => by rw [h] at htm; omega
  have hl : D.ht q.i ≤ D.ht mo := by omega
  have hsum := D.cat0_sumP T Δ hopp q hqm hrep hwit hexcl V hV hVf hte hkt htq
  have he := D.ev_mono 0 (fun _ => fair) D.n hsum
  change D.E 0 _ ≤ D.E 0 _ at he
  have hEa : D.Earlier (D.ht mo) (fun x => D.massR (D.paperRule T) x (D.value q.i q.b)) :=
    D.earlier_mono (D.earlier_massR _ q.i (D.top q.i q.b)) hl
  have hEt : D.Earlier (D.ht mo) (fun x => miss (D.mark t) x *
      D.massR (D.paperRule T) x (D.value q.i q.b)) := by
    intro l hl' x
    have e1 := D.earlier_miss (D.mark_lower t) l (le_trans htm hl') x
    have e2 := hEa l hl' x
    simp only at e2 ⊢
    rw [e1, e2]
  set Ma := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.i q.b)) with hMa
  set Mp := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.k q.c)) with hMp
  set Mh := D.E 0 (fun x => D.massR (D.paperRule T) x (D.mark j)) with hMh
  set Mt := D.E 0 (fun x => miss (D.mark t) x * D.massR (D.paperRule T) x (D.value q.i q.b))
    with hMt
  set X := D.E 0 (fun x => miss (D.mark q.k) x * ∑ s : J → Bool, ind (V x s)) with hX
  have eL : D.E 0 (fun x => miss (D.mark q.k) x * (∑ s : J → Bool, D.dexP T V q.k q.c x s) / 2 +
        D.massR (D.paperRule T) x (D.value q.i q.b) -
        3 * (miss (D.mark q.k) x * D.massR (D.paperRule T) x (D.value q.i q.b)) / 2 +
        miss (D.mark q.k) x * (miss (D.mark t) x * D.massR (D.paperRule T) x (D.value q.i q.b)) / 4) =
      (samples J / 2 - X - D.testCostP T V q.k q.c) / 2 + Ma - 3 * (Ma / 2) / 2 + Mt / 2 / 4 := by
    rw [D.E_add, D.E_sub, D.E_add, D.E_div, D.E_div, D.E_div, D.E_mul,
      D.fair_draw htk hmn hEa, D.fair_draw htk hmn hEt, D.dex_meanP hh complete T V q.k q.c]
  have eR : D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.k q.c) +
        D.massR (D.paperRule T) x (D.value q.i q.b) - 3 * D.massR (D.paperRule T) x (D.mark j)) =
      Mp + Ma - 3 * Mh := by
    rw [D.E_sub, D.E_add, D.E_mul]
  rw [eL, eR] at he
  have hg := D.witness_gainR hh complete T q.earlier (q.pair.trans (add_comm _ _)) hu hA
  have htj : D.Top (D.ht q.k) (D.mark j) :=
    D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
  have hkn : D.ht q.k < D.n := lt_trans q.below (D.bound j)
  unfold collapseR lossR pickedR at hg
  rw [D.fair_draw htj hkn (D.earlier_massR _ q.k htj)] at hg
  unfold pickedR
  have key : 15 * samples J / 128 + Ma / 4 + Mt / 8 ≤ Mp + Ma - 3 * Mh := by
    linarith only [he, hB]
  have k2 := div_le_div_of_nonneg_right key hS.le
  have eq1 : (15 * samples J / 128 + Ma / 4 + Mt / 8) / samples J =
      15/128 + Ma / samples J / 4 + Mt / (8 * samples J) := by
    field_simp
  have eq2 : (Mp + Ma - 3 * Mh) / samples J =
      Mp / samples J + Ma / samples J - 3 * (2 * (Mh / 2 / samples J)) := by
    field_simp
  linarith only [k2, eq1, eq2, hg]

/-- The reduction averaged over the optional coins. -/
theorem cat0_mixP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark q.k = D.value mo bu + D.value qo ba)
    (hP : ∀ ω, D.PSideP (Tf ω) q.k q.c mo qo bu ba)
    {t : J} {e : Bool} (hte : (t = mo ∧ e = bu) ∨ (t = qo ∧ e = ba))
    (hkt : D.ht q.i < D.ht t) :
    15/128 + (∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.i q.b) / 4 +
      (∑ ω, w ω * D.E 0 (fun x => miss (D.mark t) x *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b))) / (8 * samples J) ≤
      ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have h := Finset.sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) =>
    mul_le_mul_of_nonneg_left (D.cat0_ruleP hh complete (Tf ω) (Δ ω) (hopp ω) q (hu ω) (hA ω)
      hqm hrep (hP ω) hte hkt) (hw ω)
  have e1 : ∑ ω, w ω * (15/128 + D.pickedR (D.paperRule (Tf ω)) q.i q.b / 4 +
      D.E 0 (fun x => miss (D.mark t) x * D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) /
        (8 * samples J)) =
      15/128 * ∑ ω, w ω + (∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.i q.b) / 4 +
      (∑ ω, w ω * D.E 0 (fun x => miss (D.mark t) x *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b))) / (8 * samples J) := by
    simp only [mul_add, sum_add_distrib, mul_sum, sum_div]
    congr 1
    · congr 1
      · exact sum_congr rfl fun ω _ => by ring
      · exact sum_congr rfl fun ω _ => by ring
    · exact sum_congr rfl fun ω _ => by ring
  rw [e1, hsum, mul_one] at h
  exact h

/-- **The category-0 bound** from `AcceptBound` for `a` and `E(F(a) | I_t = 1) ≥ 5/64`:
`15/128 + 15/512 + 5/1024 = 155/1024` (Draft 8509–8524). -/
theorem cat0_boundP (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    {mo qo : J} {bu ba : Bool} (hqm : D.ht qo < D.ht mo)
    (hrep : D.mark q.k = D.value mo bu + D.value qo ba)
    (hP : ∀ ω, D.PSideP (Tf ω) q.k q.c mo qo bu ba)
    {t : J} {e : Bool} (hte : (t = mo ∧ e = bu) ∨ (t = qo ∧ e = ba))
    (hkt : D.ht q.i < D.ht t)
    (acc : 15/128 ≤ ∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) q.i q.b)
    (hcond : 5 * samples J / 128 ≤ ∑ ω, w ω * D.E 0 (fun x => miss (D.mark t) x *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b))) :
    (155/1024 : ℝ) ≤ ∑ ω, w ω * D.gainR (D.paperRule (Tf ω)) j := by
  have h := D.cat0_mixP hh complete w Tf hw hsum Δ hopp q hu hA hqm hrep hP hte hkt
  have hS := samples_pos (J := J)
  have h2 : (5 * samples J / 128) / (8 * samples J) ≤ (∑ ω, w ω * D.E 0 (fun x =>
      miss (D.mark t) x * D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b))) / (8 * samples J) :=
    div_le_div_of_nonneg_right hcond (by positivity)
  have h3 : (5 * samples J / 128) / (8 * samples J) = 5/1024 := by
    field_simp
    ring
  linarith only [h, h2, h3, acc]

/-- **The exceptional alternative** (Draft 8519–8523): if `top(h_t) = k`, the bit `k` is fresh
for `F(a)`, so `E[I_t massR(a)] = S pickedR(a)/2`. -/
theorem cat0_excP (T : PaperTests J A) {ia t : J} (b : Bool) (ht : D.Top (D.ht ia) (D.mark t)) :
    D.E 0 (fun x => miss (D.mark t) x * D.massR (D.paperRule T) x (D.value ia b)) =
      samples J * D.pickedR (D.paperRule T) ia b / 2 := by
  rw [D.fair_draw ht (D.bound ia) (D.earlier_massR _ ia (D.top ia b))]
  unfold pickedR
  have hS := samples_pos (J := J)
  field_simp

/-- The exceptional alternative averaged: `AcceptBound` for `a` gives `5 S/128`. -/
theorem cat0_exc_mixP {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A)
    {ia t : J} (b : Bool) (ht : D.Top (D.ht ia) (D.mark t))
    (acc : 15/128 ≤ ∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) ia b) :
    5 * samples J / 128 ≤ ∑ ω, w ω * D.E 0 (fun x => miss (D.mark t) x *
      D.massR (D.paperRule (Tf ω)) x (D.value ia b)) := by
  simp only [D.cat0_excP (Tf _) b ht]
  have hS := samples_pos (J := J)
  have e : ∑ ω, w ω * (samples J * D.pickedR (D.paperRule (Tf ω)) ia b / 2) =
      samples J / 2 * ∑ ω, w ω * D.pickedR (D.paperRule (Tf ω)) ia b := by
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  rw [e]
  nlinarith

end System
end Reservations.Selection
