import Reservations.SpectralFirst

/-!
# The second derivative formula for a determinantal exit law (Draft lines 1182–1191)

"`E[N_i(N_i−1)t^{N−2}] = ∑_{j≠k} q_j q_k (A_jj A_kk − A_jk²) ∏_{l≠j,k}(1−q_l+tq_l)`.
Indeed the unchanged columns are diagonal in the eigenbasis and the varied columns give the
corresponding minors."

As in `SpectralFirst`, the orthogonal diagonalization `K_S = V diag(λ) Vᵀ` is a hypothesis.
Write `β_l = 1 + (t−1)λ_l` and `G = V diag(λ/β) Vᵀ` (for `t > 0` all `β_l > 0`).

* `zero_det`: zeroing the variables at injectively picked labels `g`,
  `det(1 + (t−1)K_S − t K_S Π Πᵀ) = (∏ β) · det(1 − t G_gg)` (Sylvester after conjugation).
* `pair_avg`: by inclusion–exclusion over the two marked labels,
  `E[1{e,e' ∈ X} t^N] = (∏ β) t² (G_ee G_e'e' − G_ee' G_e'e)`.
* `pair_spectral`: in the eigenbasis this is
  `t² ∑_{j≠k} λ_j λ_k (V_ej² V_e'k² − V_ej V_e'j V_ek V_e'k) ∏_{l≠j,k} β_l`.
* `second_poly`: summing over ordered pairs of distinct labels of a child `C`,
  `E[N_C(N_C−1) t^N] = t² ∑_{j≠k} λ_j λ_k (A_jj A_kk − A_jk²) ∏_{l≠j,k} β_l` for `t > 0`.
* `second_formula`: the same for every function of `N`, against the trial law;
  `second_input`: the `second` input of `Single.endpoint_hit` with `D = ChildMatrix.Dfun` and
  `A_jk = √(λ_j λ_k) · A_jk`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix

variable {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]

/-! ### Picking coordinate columns -/

section
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- The coordinate columns `e_{g k}`. -/
def pick (g : ι → n) : Matrix n ι ℝ := fun i k => if i = g k then 1 else 0

theorem pick_conj (g : ι → n) (M : Matrix n n ℝ) :
    (pick g)ᵀ * M * pick g = M.submatrix g g := by
  ext k k'
  simp only [Matrix.mul_apply, transpose_apply, pick, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, submatrix_apply]

theorem pick_mul_transpose (g : ι → n) (hg : Function.Injective g) (i i' : n) :
    (pick g * (pick g)ᵀ) i i' = if i = i' then (if ∃ k, i = g k then 1 else 0) else 0 := by
  simp only [Matrix.mul_apply, transpose_apply, pick, mul_ite, mul_one, mul_zero]
  by_cases hii : i = i'
  · subst hii
    rw [if_pos rfl]
    by_cases hk : ∃ k, i = g k
    · obtain ⟨k0, hk0⟩ := hk
      rw [if_pos ⟨k0, hk0⟩, Fintype.sum_eq_single k0]
      · simp [hk0]
      · intro k hk
        have : i ≠ g k := fun h' => hk (hg (h'.symm.trans hk0))
        simp [this]
    · rw [if_neg hk]
      refine Fintype.sum_eq_zero _ fun k => ?_
      have : i ≠ g k := fun h' => hk ⟨k, h'⟩
      simp [this]
  · rw [if_neg hii]
    refine Fintype.sum_eq_zero _ fun k => ?_
    by_cases h1 : i' = g k
    · have : i ≠ g k := fun h2 => hii (h2.trans h1.symm)
      simp [h1, this]
    · simp [h1]

/-- `G = V diag(λ/β) Vᵀ` with `β = 1 + (t−1)λ`. -/
def resolvent (V : Matrix n n ℝ) (lam : n → ℝ) (t : ℝ) : Matrix n n ℝ :=
  V * diagonal (fun j => lam j / (1 + (t - 1) * lam j)) * Vᵀ

/-- Zeroing the variables at the picked labels, in the eigenbasis. -/
theorem zero_det (V : Matrix n n ℝ) (lam : n → ℝ) (hV : Vᵀ * V = 1) (t : ℝ)
    (hβ : ∀ j, 1 + (t - 1) * lam j ≠ 0) (g : ι → n) :
    (1 + (t - 1) • (V * diagonal lam * Vᵀ) -
        t • ((V * diagonal lam * Vᵀ) * (pick g * (pick g)ᵀ))).det =
      (∏ j, (1 + (t - 1) * lam j)) * (1 - t • (resolvent V lam t).submatrix g g).det := by
  unfold resolvent
  set β : n → ℝ := fun j => 1 + (t - 1) * lam j with hβdef
  set γ : n → ℝ := fun j => lam j / (1 + (t - 1) * lam j) with hγdef
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hlam : diagonal β * diagonal γ = diagonal lam := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    simp only [hβdef, hγdef]
    field_simp [hβ j]
  have hB : (1 : Matrix n n ℝ) + (t - 1) • (V * diagonal lam * Vᵀ) = V * diagonal β * Vᵀ := by
    rw [show diagonal β = 1 + (t - 1) • diagonal lam by
      ext i j; by_cases hij : i = j <;> simp [hβdef, diagonal_apply, hij],
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hV', Matrix.mul_smul, Matrix.smul_mul]
  have key : (1 : Matrix n n ℝ) + (t - 1) • (V * diagonal lam * Vᵀ) -
      t • ((V * diagonal lam * Vᵀ) * (pick g * (pick g)ᵀ)) =
      V * diagonal β * (1 - (t • (diagonal γ * Vᵀ * pick g)) * ((pick g)ᵀ * V)) * Vᵀ := by
    rw [hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    congr 1
    rw [← hlam]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hV', Matrix.mul_one]
  rw [key, det_mul, det_mul, det_mul, det_transpose, det_one_sub_mul_comm, det_diagonal]
  have hc : ((pick g)ᵀ * V) * (t • (diagonal γ * Vᵀ * pick g)) =
      t • (V * diagonal γ * Vᵀ).submatrix g g := by
    rw [← pick_conj, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  rw [hc]
  have hdet := det_orth_sq hV
  calc V.det * (∏ j, β j) * (1 - t • (V * diagonal γ * Vᵀ).submatrix g g).det * V.det
      = (V.det * V.det) * ((∏ j, β j) *
          (1 - t • (V * diagonal γ * Vᵀ).submatrix g g).det) := by ring
    _ = _ := by rw [hdet, one_mul]

end

/-! ### Two marked labels -/

section
variable {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}

/-- The generating function with the variables at injectively picked labels set to zero. -/
theorem restrict_zero (h : Determinantal q X K) (S : Finset E) {ι : Type} [Fintype ι]
    [DecidableEq ι] (g : ι → S) (hg : Function.Injective g) (Z : Finset E)
    (hZ : ∀ s : S, (s : E) ∈ Z ↔ ∃ k, s = g k) (t : ℝ) :
    q.avg (fun w => ∏ e ∈ X w ∩ S, (if e ∈ Z then (0:ℝ) else t)) =
      (1 + (t - 1) • sub K S - t • (sub K S * (pick g * (pick g)ᵀ))).det := by
  rw [restrict_avg h S]
  congr 1
  have hd : diagonal (fun s : S => if (s : E) ∈ Z then (0:ℝ) else t) - 1 =
      (t - 1) • (1 : Matrix S S ℝ) - t • (pick g * (pick g)ᵀ) := by
    ext i i'
    rw [Matrix.sub_apply, Matrix.sub_apply, diagonal_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply, pick_mul_transpose g hg]
    by_cases hii : i = i'
    · subst hii
      by_cases hk : ∃ k, i = g k
      · simp [hk, (hZ i).mpr hk]
      · have hk' : (i : E) ∉ Z := fun h' => hk ((hZ i).mp h')
        simp [hk, hk']
    · simp [hii]
  rw [hd, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, add_sub_assoc]

/-- Inclusion–exclusion over two distinct marked labels. -/
theorem pair_avg (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ) (lam : S → ℝ)
    (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) (t : ℝ)
    (hβ : ∀ j, 1 + (t - 1) * lam j ≠ 0) (s0 s1 : S) (hne : s0 ≠ s1) :
    q.avg (fun w => (if (s0 : E) ∈ X w then (1:ℝ) else 0) *
        (if (s1 : E) ∈ X w then (1:ℝ) else 0) * t ^ (X w ∩ S).card) =
      (∏ j, (1 + (t - 1) * lam j)) * t ^ 2 *
        (resolvent V lam t s0 s0 * resolvent V lam t s1 s1 -
          resolvent V lam t s0 s1 * resolvent V lam t s1 s0) := by
  have hne' : (s0 : E) ≠ (s1 : E) := fun h' => hne (Subtype.ext h')
  have g0 : Function.Injective (![] : Fin 0 → S) := fun a => Fin.elim0 a
  have g1 : Function.Injective ![s0] := fun a b _ => Subsingleton.elim a b
  have g1' : Function.Injective ![s1] := fun a b _ => Subsingleton.elim a b
  have g2 : Function.Injective ![s0, s1] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hne]
  have F0 := restrict_zero h S (![] : Fin 0 → S) g0 ∅ (fun s => by simp) t
  have F1 := restrict_zero h S ![s0] g1 {(s0 : E)} (fun s =>
    ⟨fun hs => ⟨0, Subtype.ext (mem_singleton.mp hs)⟩,
      fun ⟨k, hk⟩ => mem_singleton.mpr (by rw [hk, Subsingleton.elim k 0]; rfl)⟩) t
  have F1' := restrict_zero h S ![s1] g1' {(s1 : E)} (fun s =>
    ⟨fun hs => ⟨0, Subtype.ext (mem_singleton.mp hs)⟩,
      fun ⟨k, hk⟩ => mem_singleton.mpr (by rw [hk, Subsingleton.elim k 0]; rfl)⟩) t
  have F2 := restrict_zero h S ![s0, s1] g2 {(s0 : E), (s1 : E)} (fun s => by
    constructor
    · intro hs
      rcases mem_insert.mp hs with h' | h'
      · exact ⟨0, Subtype.ext h'⟩
      · exact ⟨1, Subtype.ext (mem_singleton.mp h')⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)) t
  rw [hK, zero_det V lam hV t hβ] at F0 F1 F1' F2
  rw [det_isEmpty] at F0
  rw [det_fin_one] at F1 F1'
  rw [det_fin_two] at F2
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by
    decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.smul_apply,
    submatrix_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at F1 F1' F2
  -- pointwise inclusion–exclusion
  have hz : ∀ (w : Ω) (Z : Finset E), (∀ e ∈ X w ∩ S, e ∉ Z) →
      ∏ e ∈ X w ∩ S, (if e ∈ Z then (0:ℝ) else t) = t ^ (X w ∩ S).card := by
    intro w Z hP
    rw [prod_ite_of_false hP, prod_const]
  have hzero : ∀ (w : Ω) (Z : Finset E) (e0 : E), e0 ∈ X w ∩ S → e0 ∈ Z →
      ∏ e ∈ X w ∩ S, (if e ∈ Z then (0:ℝ) else t) = 0 := by
    intro w Z e0 he hP
    exact prod_eq_zero he (if_pos hP)
  have m0 : (s0 : E) ∈ S := s0.2
  have m1 : (s1 : E) ∈ S := s1.2
  have hpt : ∀ w, (if (s0 : E) ∈ X w then (1:ℝ) else 0) * (if (s1 : E) ∈ X w then (1:ℝ) else 0) *
      t ^ (X w ∩ S).card =
      (∏ e ∈ X w ∩ S, (if e ∈ (∅ : Finset E) then (0:ℝ) else t)) -
      (∏ e ∈ X w ∩ S, (if e ∈ ({(s0 : E)} : Finset E) then (0:ℝ) else t)) -
      (∏ e ∈ X w ∩ S, (if e ∈ ({(s1 : E)} : Finset E) then (0:ℝ) else t)) +
      (∏ e ∈ X w ∩ S, (if e ∈ ({(s0 : E), (s1 : E)} : Finset E) then (0:ℝ) else t)) := by
    intro w
    rw [hz w ∅ (fun e _ => notMem_empty e)]
    by_cases a : (s0 : E) ∈ X w <;> by_cases b : (s1 : E) ∈ X w
    · rw [if_pos a, if_pos b, hzero w _ s0 (mem_inter.mpr ⟨a, m0⟩) (mem_singleton_self _),
        hzero w _ s1 (mem_inter.mpr ⟨b, m1⟩) (mem_singleton_self _),
        hzero w _ s0 (mem_inter.mpr ⟨a, m0⟩) (by simp)]
      ring
    · rw [if_pos a, if_neg b, hzero w _ s0 (mem_inter.mpr ⟨a, m0⟩) (mem_singleton_self _),
        hz w {(s1 : E)} (fun e he h' => b ((mem_singleton.mp h') ▸ (mem_inter.mp he).1)),
        hzero w _ s0 (mem_inter.mpr ⟨a, m0⟩) (by simp)]
      ring
    · rw [if_neg a, if_pos b,
        hz w {(s0 : E)} (fun e he h' => a ((mem_singleton.mp h') ▸ (mem_inter.mp he).1)),
        hzero w _ s1 (mem_inter.mpr ⟨b, m1⟩) (mem_singleton_self _),
        hzero w _ s1 (mem_inter.mpr ⟨b, m1⟩) (by simp)]
      ring
    · rw [if_neg a, if_neg b,
        hz w {(s0 : E)} (fun e he h' => a ((mem_singleton.mp h') ▸ (mem_inter.mp he).1)),
        hz w {(s1 : E)} (fun e he h' => b ((mem_singleton.mp h') ▸ (mem_inter.mp he).1)),
        hz w {(s0 : E), (s1 : E)} (fun e he h' => by
          rcases mem_insert.mp h' with h'' | h''
          · exact a (h'' ▸ (mem_inter.mp he).1)
          · exact b ((mem_singleton.mp h'') ▸ (mem_inter.mp he).1))]
      ring
  rw [funext hpt, q.avg_add, q.avg_sub, q.avg_sub, F0, F1, F1', F2]
  ring

/-- The pair formula in the eigenbasis. -/
theorem pair_spectral (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ) (lam : S → ℝ)
    (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) (t : ℝ)
    (hβ : ∀ j, 1 + (t - 1) * lam j ≠ 0) (s0 s1 : S) (hne : s0 ≠ s1) :
    q.avg (fun w => (if (s0 : E) ∈ X w then (1:ℝ) else 0) *
        (if (s1 : E) ∈ X w then (1:ℝ) else 0) * t ^ (X w ∩ S).card) =
      t ^ 2 * ∑ j, ∑ k, (if j = k then 0 else lam j * lam k *
        ∏ l ∈ (univ.erase j).erase k, (1 + (t - 1) * lam l)) *
          (V s0 j ^ 2 * V s1 k ^ 2 - V s0 j * V s1 j * (V s0 k * V s1 k)) := by
  rw [pair_avg h S V lam hV hK t hβ s0 s1 hne]
  have hG : ∀ i i', resolvent V lam t i i' =
      ∑ j, V i j * (lam j / (1 + (t - 1) * lam j)) * V i' j := by
    intro i i'
    simp only [resolvent, Matrix.mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, if_true]
  rw [hG, hG, hG, hG, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib,
    show ∀ x : ℝ, (∏ j, (1 + (t - 1) * lam j)) * t ^ 2 * x =
      t ^ 2 * ((∏ j, (1 + (t - 1) * lam j)) * x) from fun x => by ring]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    ring
  · rw [if_neg hjk]
    have hprod : ∏ l, (1 + (t - 1) * lam l) = (1 + (t - 1) * lam j) *
        ((1 + (t - 1) * lam k) * ∏ l ∈ (univ.erase j).erase k, (1 + (t - 1) * lam l)) := by
      rw [mul_prod_erase (univ.erase j) (fun l => 1 + (t - 1) * lam l)
        (mem_erase.mpr ⟨Ne.symm hjk, mem_univ k⟩),
        mul_prod_erase univ (fun l => 1 + (t - 1) * lam l) (mem_univ j)]
    rw [hprod]
    field_simp [hβ j, hβ k]

theorem ordered_cast (n : ℕ) : (Single.ordered n : ℝ) = (n : ℝ) ^ 2 - n := by
  unfold Single.ordered
  rcases n with _ | m
  · simp
  · rw [Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_succ]
    ring

theorem sum4_comm {α β : Type} [Fintype β] (C : Finset α) (F : α → α → β → β → ℝ) :
    ∑ a ∈ C, ∑ b ∈ C, ∑ j, ∑ k, F a b j k = ∑ j, ∑ k, ∑ a ∈ C, ∑ b ∈ C, F a b j k := by
  calc ∑ a ∈ C, ∑ b ∈ C, ∑ j, ∑ k, F a b j k
      = ∑ a ∈ C, ∑ j, ∑ b ∈ C, ∑ k, F a b j k := sum_congr rfl fun a _ => sum_comm
    _ = ∑ j, ∑ a ∈ C, ∑ b ∈ C, ∑ k, F a b j k := sum_comm
    _ = ∑ j, ∑ a ∈ C, ∑ k, ∑ b ∈ C, F a b j k :=
        sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_comm
    _ = ∑ j, ∑ k, ∑ a ∈ C, ∑ b ∈ C, F a b j k := sum_congr rfl fun j _ => sum_comm

/-- **The second derivative formula**, as a polynomial identity for `t` with all `β_l ≠ 0`. -/
theorem second_poly (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ) (lam : S → ℝ)
    (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) (C : Finset S) (t : ℝ)
    (hβ : ∀ j, 1 + (t - 1) * lam j ≠ 0) :
    q.avg (fun w => (Single.ordered (X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) *
        t ^ (X w ∩ S).card) =
      t ^ 2 * ∑ j, ∑ k, (if j = k then 0 else lam j * lam k *
        ∏ l ∈ (univ.erase j).erase k, (1 + (t - 1) * lam l)) *
          ((∑ s ∈ C, V s j ^ 2) * (∑ s ∈ C, V s k ^ 2) - (∑ s ∈ C, V s j * V s k) ^ 2) := by
  set a : Ω → S → ℝ := fun w s => if (s : E) ∈ X w then (1:ℝ) else 0 with ha
  have hcard : ∀ w, ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) = ∑ s ∈ C, a w s := by
    intro w
    rw [inter_comm, ← filter_mem_eq_inter, card_filter, Nat.cast_sum, sum_map]
    exact sum_congr rfl fun s _ => by by_cases hs : (s : E) ∈ X w <;> simp [ha, hs]
  have ha2 : ∀ w s, a w s * a w s = a w s := by
    intro w s; simp only [ha]; split <;> norm_num
  have hpt : ∀ w, (Single.ordered (X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) *
      t ^ (X w ∩ S).card = ∑ s0 ∈ C, ∑ s1 ∈ C,
        (if s0 = s1 then 0 else a w s0 * a w s1 * t ^ (X w ∩ S).card) := by
    intro w
    rw [ordered_cast, hcard]
    have e : ∀ s0 ∈ C, ∑ s1 ∈ C, (if s0 = s1 then (0:ℝ) else a w s0 * a w s1 * t ^ (X w ∩ S).card) =
        a w s0 * (∑ s1 ∈ C, a w s1) * t ^ (X w ∩ S).card - a w s0 * t ^ (X w ∩ S).card := by
      intro s0 hs0
      rw [← sum_erase_add C _ hs0, if_pos rfl, add_zero, mul_sum, sum_mul,
        ← sum_erase_add C (fun s1 => a w s0 * a w s1 * t ^ (X w ∩ S).card) hs0, ha2]
      have : ∑ x ∈ C.erase s0, (if s0 = x then (0:ℝ) else a w s0 * a w x * t ^ (X w ∩ S).card) =
          ∑ x ∈ C.erase s0, a w s0 * a w x * t ^ (X w ∩ S).card :=
        sum_congr rfl fun x hx => by rw [if_neg (Ne.symm (ne_of_mem_erase hx))]
      rw [this]
      ring
    rw [sum_congr rfl e, sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
    ring
  rw [funext hpt, q.avg_sum C]
  have hin : ∀ s0 ∈ C, q.avg (fun w => ∑ s1 ∈ C,
      (if s0 = s1 then 0 else a w s0 * a w s1 * t ^ (X w ∩ S).card)) =
      ∑ s1 ∈ C, t ^ 2 * ∑ j, ∑ k, (if j = k then 0 else lam j * lam k *
        ∏ l ∈ (univ.erase j).erase k, (1 + (t - 1) * lam l)) *
          (V s0 j ^ 2 * V s1 k ^ 2 - V s0 j * V s1 j * (V s0 k * V s1 k)) := by
    intro s0 _
    rw [q.avg_sum C]
    refine sum_congr rfl fun s1 _ => ?_
    by_cases hss : s0 = s1
    · subst hss
      have hz : (fun w => if s0 = s0 then (0:ℝ) else a w s0 * a w s0 * t ^ (X w ∩ S).card) =
          fun _ => 0 := by
        funext w; rw [if_pos rfl]
      rw [hz, q.avg_const]
      symm
      rw [mul_eq_zero]
      right
      exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => by ring
    · have hz : (fun w => if s0 = s1 then (0:ℝ) else a w s0 * a w s1 * t ^ (X w ∩ S).card) =
          fun w => a w s0 * a w s1 * t ^ (X w ∩ S).card := by
        funext w; rw [if_neg hss]
      rw [hz]
      exact pair_spectral h S V lam hV hK t hβ s0 s1 hss
  refine (sum_congr rfl hin).trans ?_
  simp_rw [← mul_sum]
  congr 1
  rw [sum4_comm C (fun s0 s1 j k => (if j = k then 0 else lam j * lam k *
        ∏ l ∈ (univ.erase j).erase k, (1 + (t - 1) * lam l)) *
          (V s0 j ^ 2 * V s1 k ^ 2 - V s0 j * V s1 j * (V s0 k * V s1 k)))]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have hAB : (∑ s ∈ C, V s j ^ 2) * (∑ s ∈ C, V s k ^ 2) - (∑ s ∈ C, V s j * V s k) ^ 2 =
      ∑ s0 ∈ C, ∑ s1 ∈ C, (V s0 j ^ 2 * V s1 k ^ 2 - V s0 j * V s1 j * (V s0 k * V s1 k)) := by
    rw [sq, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s0 _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s1 _ => by ring
  rw [hAB, mul_sum]
  exact sum_congr rfl fun s0 _ => by rw [mul_sum]

end

/-! ### Every function of the count, and the `second` input -/

section
variable {J : Type} [Fintype J] [DecidableEq J]

theorem trial_drop2 (a : J → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) 1) (j k : J) (hjk : j ≠ k)
    (t : ℝ) :
    (trialLaw a ha).avg (fun T => t ^ (2 + T.card - EightCoord.zeta T j - EightCoord.zeta T k)) =
      t ^ 2 * ∏ l ∈ (univ.erase j).erase k, (a l * t + (1 - a l)) := by
  have hx : ∀ T : Finset J, t ^ (2 + T.card - EightCoord.zeta T j - EightCoord.zeta T k) =
      t ^ 2 * ∏ i ∈ T, (if i = j ∨ i = k then 1 else t) := by
    intro T
    rw [prod_ite, prod_const_one, one_mul, prod_const, ← pow_add]
    congr 1
    have hf : T.filter (fun i => ¬(i = j ∨ i = k)) = (T.erase j).erase k := by
      ext i; simp only [mem_filter, mem_erase, not_or]; tauto
    rw [hf]
    unfold EightCoord.zeta
    by_cases hj : j ∈ T <;> by_cases hk : k ∈ T
    · have hk' : k ∈ T.erase j := mem_erase.mpr ⟨Ne.symm hjk, hk⟩
      rw [if_pos hj, if_pos hk, card_erase_of_mem hk', card_erase_of_mem hj]
      have h2 : 2 ≤ T.card := by
        have := card_le_card (show ({j, k} : Finset J) ⊆ T by
          intro i hi; rcases mem_insert.mp hi with h' | h'
          · exact h' ▸ hj
          · exact (mem_singleton.mp h') ▸ hk)
        rwa [card_pair hjk] at this
      omega
    · have hk' : k ∉ T.erase j := fun h' => hk (mem_of_mem_erase h')
      rw [if_pos hj, if_neg hk, erase_eq_of_notMem hk', card_erase_of_mem hj]
      have := card_pos.mpr ⟨j, hj⟩
      omega
    · have hk' : k ∈ T.erase j := mem_erase.mpr ⟨Ne.symm hjk, hk⟩
      rw [if_neg hj, if_pos hk, card_erase_of_mem hk', erase_eq_of_notMem hj]
      have := card_pos.mpr ⟨k, hk⟩
      omega
    · have hk' : k ∉ T.erase j := fun h' => hk (mem_of_mem_erase h')
      rw [if_neg hj, if_neg hk, erase_eq_of_notMem hk', erase_eq_of_notMem hj]
      omega
  rw [funext hx, (trialLaw a ha).avg_smul (t ^ 2)
    (fun T => ∏ i ∈ T, (if i = j ∨ i = k then 1 else t)), trial_prod,
    ← mul_prod_erase univ _ (mem_univ j),
    ← mul_prod_erase (univ.erase j) _ (mem_erase.mpr ⟨Ne.symm hjk, mem_univ k⟩)]
  rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
  simp only [mul_one, add_sub_cancel, one_mul]
  exact congrArg _ (prod_congr rfl fun i hi => by
    rw [if_neg (by
      rintro (h' | h')
      · exact ne_of_mem_erase (mem_of_mem_erase hi) h'
      · exact ne_of_mem_erase hi h')])

end

/-- `sum_eq_of_gen` from the generating functions at positive arguments only. -/
theorem sum_eq_of_gen_pos {α β : Type} (s : Finset α) (s' : Finset β) (u : α → ℝ) (u' : β → ℝ)
    (N : α → ℕ) (N' : β → ℕ)
    (h : ∀ t : ℝ, 0 < t → ∑ a ∈ s, u a * t ^ N a = ∑ b ∈ s', u' b * t ^ N' b) (f : ℕ → ℝ) :
    ∑ a ∈ s, u a * f (N a) = ∑ b ∈ s', u' b * f (N' b) := by
  classical
  let P : Polynomial ℝ := ∑ a ∈ s, Polynomial.C (u a) * Polynomial.X ^ N a
  let P' : Polynomial ℝ := ∑ b ∈ s', Polynomial.C (u' b) * Polynomial.X ^ N' b
  have hP : P = P' := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro t ht
    simp only [Set.mem_ofPred_eq, P, P', Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact h t ht
  have h2 : ∀ t : ℝ, ∑ a ∈ s, u a * t ^ N a = ∑ b ∈ s', u' b * t ^ N' b := by
    intro t
    have := congrArg (Polynomial.eval t) hP
    simpa [P, P', Polynomial.eval_finsetSum] using this
  exact sum_eq_of_gen s s' u u' N N' h2 f

section
variable {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}

/-- **The second derivative formula, for every function of the count.** -/
theorem second_formula (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ)
    (lam : S → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1)
    (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) (C : Finset S) (f : ℕ → ℝ) :
    q.avg (fun w => (Single.ordered (X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) *
        f (X w ∩ S).card) =
      ∑ j, ∑ k, (if j = k then 0 else lam j * lam k *
        ((∑ s ∈ C, V s j ^ 2) * (∑ s ∈ C, V s k ^ 2) - (∑ s ∈ C, V s j * V s k) ^ 2)) *
        (trialLaw lam hl).avg (fun T => f (2 + T.card - EightCoord.zeta T j -
          EightCoord.zeta T k)) := by
  set cf : S → S → ℝ := fun j k => if j = k then 0 else lam j * lam k *
      ((∑ s ∈ C, V s j ^ 2) * (∑ s ∈ C, V s k ^ 2) - (∑ s ∈ C, V s j * V s k) ^ 2) with hcf
  have hL : ∀ g : ℕ → ℝ, q.avg (fun w =>
      (Single.ordered (X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) * g (X w ∩ S).card) =
      ∑ w ∈ (univ : Finset Ω), (q.mass w *
        (Single.ordered (X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ)) *
          g (X w ∩ S).card := by
    intro g
    unfold Law.avg
    exact sum_congr rfl fun w _ => by ring
  have hR : ∀ g : ℕ → ℝ, ∑ j, ∑ k, cf j k *
      (trialLaw lam hl).avg (fun T => g (2 + T.card - EightCoord.zeta T j - EightCoord.zeta T k)) =
      ∑ x ∈ (univ : Finset ((S × S) × Finset S)), (cf x.1.1 x.1.2 * (trialLaw lam hl).mass x.2) *
        g (2 + x.2.card - EightCoord.zeta x.2 x.1.1 - EightCoord.zeta x.2 x.1.2) := by
    intro g
    rw [← univ_product_univ, sum_product, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    unfold Law.avg
    rw [mul_sum]
    exact sum_congr rfl fun T _ => by ring
  rw [hL f, hR f]
  apply sum_eq_of_gen_pos
  intro t ht
  rw [← hL (fun n => t ^ n), ← hR (fun n => t ^ n)]
  have hβ : ∀ j, 1 + (t - 1) * lam j ≠ 0 := by
    intro j
    have h1 := (hl j).1
    have h2 := (hl j).2
    nlinarith [mul_nonneg ht.le h1]
  rw [second_poly h S V lam hV hK C t hβ, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hjk : j = k
  · simp [hcf, hjk]
  · rw [trial_drop2 lam hl j k hjk t]
    simp only [hcf, if_neg hjk]
    have e : ∏ l ∈ (univ.erase j).erase k, (1 + (t - 1) * lam l) =
        ∏ l ∈ (univ.erase j).erase k, (lam l * t + (1 - lam l)) :=
      prod_congr rfl fun l _ => by ring
    rw [e]
    ring

/-- **The `second` input of `Single.endpoint_hit`** for a child of positive mean, with
`h_j = λ_j A_jj/μ`, `A_jk = √(λ_j λ_k) · A_jk` and `D = ChildMatrix.Dfun` under the trial law. -/
theorem second_input (h : Determinantal q X K) (S : Finset E) (V : Matrix S S ℝ)
    (lam : S → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1)
    (hV : Vᵀ * V = 1) (hK : sub K S = V * diagonal lam * Vᵀ) (C : Finset S)
    (r R c M a : ℝ)
    (hm : 0 < q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ))) :
    q.avg (fun w => (Single.ordered (X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ) *
        Single.charge r R c M a (X w ∩ S).card) =
      ∑ j, ∑ k, (q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ)) ^ 2 *
        (lam j * (∑ s ∈ C, V s j ^ 2) /
          q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ))) *
        (lam k * (∑ s ∈ C, V s k ^ 2) /
          q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ))) -
        (Real.sqrt (lam j * lam k) * (∑ s ∈ C, V s j * V s k)) ^ 2) *
        ChildMatrix.Dfun (trialLaw lam hl) (fun T => T) r R c M a j k := by
  set m := q.avg (fun w => ((X w ∩ C.map (Function.Embedding.subtype _)).card : ℝ)) with hmdef
  rw [second_formula h S V lam hl hV hK C]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  unfold ChildMatrix.Dfun
  by_cases hjk : j = k
  · simp [hjk]
  · rw [if_neg hjk, if_pos hjk, mul_pow, Real.sq_sqrt (mul_nonneg (hl j).1 (hl k).1)]
    congr 1
    field_simp

end

end Reservations.Exterior.Spectral
