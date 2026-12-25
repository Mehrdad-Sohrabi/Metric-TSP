import Reservations.Occupancy
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Instances.Matrix

/-!
# Determinantal exit laws: the largest trial (Draft lines 1176–1181)

"Let `Z_j` be independent trials of means `q_j`, the eigenvalues of the kernel on the designated
exits, so `N ∼ ∑ Z_j`. Its largest parameter satisfies `q₁ ≥ 1+M−p`. Indeed the kernel on all
exits has eigenvalue one, since at least one exit is forced. Its other eigenvalues sum to `p−1`.
By interlacing they bound `∑_{j≥2} q_j = M−q₁` from above."

Everything here is stated for an abstract law `q` of random subsets `X` of a finite set `E`
that is *determinantal* with kernel `K`: `E ∏_{e ∈ X} z_e = det(1 + K (diag z − 1))` for all
real `z`. No spectral theorem is used (and none is imported).

* `count_avg`: `E t^{|X ∩ S|} = det(1 + (t−1) K_S)` for the principal submatrix `K_S`.
* `mem_avg`, `card_avg`: `P(e ∈ X) = K_ee`, `E|X ∩ S| = ∑_{e ∈ S} K_ee`.
* `form_cs`, `mulVec_eq_zero_of_form`: Cauchy–Schwarz for a positive semidefinite form.
* `rayleigh_attained`: the top Rayleigh quotient `ρ` of a positive semidefinite matrix satisfies
  `det(ρ − M) = 0` (compactness of the unit sphere).
* `top_trial`: if every outcome has an exit and `K` is positive semidefinite, then *any* trial
  representation of `|X ∩ S|` (`generating = trials a`) has a parameter
  `a_i ≥ 1 − ∑_{e ∉ S} K_ee = 1 + M − p`. The interlacing step of the draft is replaced by
  one Rayleigh quotient: for `K u = u` (forced exit: `det(1 − K) = 0`) the restriction `w` of `u`
  to `S` has `|w|⁴ ≤ (wᵀ K w)|u|²` and `u_e² ≤ K_ee |u|²`.
* `occupancy_det`: hence `M ≤ p (1 − P(|X ∩ S| = 0))` (`Occupancy.occupancy_trials`), the input
  of the draft's `b = 0` endpoint, for every independent-trial count `|X ∩ S|`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix Polynomial
open Reservations.Exterior.Trials (generating trials IndependentSum gen_eval trials_eval
  gen_mean trials_mean coefficient)
open TSPGap.Bernoulli (probCount probCount_eq_coeff)

variable {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]

/-- A law of random subsets `X` of `E` is determinantal with kernel `K`. -/
def Determinantal (q : Law Ω) (X : Ω → Finset E) (K : Matrix E E ℝ) : Prop :=
  ∀ z : E → ℝ, q.avg (fun w => ∏ e ∈ X w, z e) = (1 + K * (diagonal z - 1)).det

/-- Selection of the coordinates in `S`. -/
def sel (S : Finset E) : Matrix S E ℝ := fun s e => if (s : E) = e then 1 else 0

/-- The principal submatrix on `S`. -/
def sub (K : Matrix E E ℝ) (S : Finset E) : Matrix S S ℝ := K.submatrix (↑) (↑)

theorem transpose_mul_sel (S : Finset E) :
    (sel S)ᵀ * sel S = diagonal (fun e => if e ∈ S then 1 else 0) := by
  ext e e'
  simp only [Matrix.mul_apply, transpose_apply, sel, diagonal_apply, mul_ite, mul_one, mul_zero]
  by_cases h : e = e'
  · subst h
    by_cases hs : e ∈ S
    · rw [if_pos rfl, if_pos hs, Fintype.sum_eq_single ⟨e, hs⟩]
      · simp
      · intro s hs'
        have : (s : E) ≠ e := fun h => hs' (Subtype.ext h)
        simp [this]
    · rw [if_pos rfl, if_neg hs]
      refine Fintype.sum_eq_zero _ fun s => ?_
      have : (s : E) ≠ e := fun h => hs (h ▸ s.2)
      simp [this]
  · rw [if_neg h]
    refine Fintype.sum_eq_zero _ fun s => ?_
    by_cases h1 : (s : E) = e'
    · have : (s : E) ≠ e := fun h2 => h (h2.symm.trans h1)
      simp [this]
    · simp [h1]

theorem sel_mul_mul (K : Matrix E E ℝ) (S : Finset E) : sel S * K * (sel S)ᵀ = sub K S := by
  ext s s'
  simp only [Matrix.mul_apply, transpose_apply, sel, sub, submatrix_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (s' : E)]
  · rw [if_pos rfl, Finset.sum_eq_single (s : E)]
    · simp
    · intro e _ he
      simp [Ne.symm he]
    · simp
  · intro e _ he
    simp [Ne.symm he]
  · simp

section
variable {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}

/-- The count generating function is a principal-minor determinant. -/
theorem count_avg (h : Determinantal q X K) (S : Finset E) (t : ℝ) :
    q.avg (fun w => t ^ (X w ∩ S).card) = (1 + (t - 1) • sub K S).det := by
  have hz := h (fun e => if e ∈ S then t else 1)
  have hl : (fun w => ∏ e ∈ X w, (if e ∈ S then t else 1)) = fun w => t ^ (X w ∩ S).card := by
    funext w
    rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter]
  rw [hl] at hz
  rw [hz]
  have hd : diagonal (fun e => if e ∈ S then t else 1) - 1 = (t - 1) • ((sel S)ᵀ * sel S) := by
    rw [transpose_mul_sel]
    ext e e'
    by_cases he : e = e'
    · subst he
      by_cases hs : e ∈ S <;> simp [diagonal_apply, one_apply, hs]
    · simp [diagonal_apply, one_apply, he]
  have hm : K * ((t - 1) • ((sel S)ᵀ * sel S)) = ((t - 1) • (K * (sel S)ᵀ)) * sel S := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hd, hm, det_one_add_mul_comm, Matrix.mul_smul, ← Matrix.mul_assoc, sel_mul_mul]

/-- `P(e ∈ X) = K_ee`. -/
theorem mem_avg (h : Determinantal q X K) (e : E) :
    q.avg (fun w => if e ∈ X w then (1:ℝ) else 0) = K e e := by
  haveI : Unique ({e} : Finset E) :=
    ⟨⟨⟨e, mem_singleton_self e⟩⟩, fun s => Subtype.ext (mem_singleton.mp s.2)⟩
  have h0 := count_avg h {e} 0
  rw [det_unique] at h0
  have hl : (fun w => (0:ℝ) ^ (X w ∩ {e}).card) =
      fun w => 1 - (if e ∈ X w then (1:ℝ) else 0) := by
    funext w
    by_cases he : e ∈ X w
    · rw [if_pos he, inter_singleton_of_mem he, card_singleton]; norm_num
    · rw [if_neg he, inter_singleton_of_notMem he, card_empty]; norm_num
  rw [hl, q.avg_sub (fun _ => 1) (fun w => if e ∈ X w then (1:ℝ) else 0), q.avg_const] at h0
  have hdef : ((default : ({e} : Finset E)) : E) = e :=
    mem_singleton.mp (default : ({e} : Finset E)).2
  simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, sub, submatrix_apply, hdef,
    smul_eq_mul] at h0
  linarith

/-- `E|X ∩ S| = ∑_{e ∈ S} K_ee`. -/
theorem card_avg (h : Determinantal q X K) (S : Finset E) :
    q.avg (fun w => ((X w ∩ S).card : ℝ)) = ∑ e ∈ S, K e e := by
  have hc (w : Ω) : ((X w ∩ S).card : ℝ) = ∑ e ∈ S, (if e ∈ X w then (1:ℝ) else 0) := by
    rw [inter_comm, ← filter_mem_eq_inter, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun e _ => by split <;> simp
  rw [funext hc, q.avg_sum S (fun e w => if e ∈ X w then (1:ℝ) else 0)]
  exact sum_congr rfl fun e _ => mem_avg h e

end

/-! ### Positive semidefinite forms -/

section
variable {n : Type} [Fintype n]

theorem transpose_of_psd {M : Matrix n n ℝ} (hM : M.PosSemidef) : Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hM.1

theorem form_nonneg {M : Matrix n n ℝ} (hM : M.PosSemidef) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa using hM.dotProduct_mulVec_nonneg v

theorem form_symm {M : Matrix n n ℝ} (hM : M.PosSemidef) (a b : n → ℝ) :
    a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_of_psd hM, dotProduct_comm]

/-- Cauchy–Schwarz for a positive semidefinite form. -/
theorem form_cs {M : Matrix n n ℝ} (hM : M.PosSemidef) (u v : n → ℝ) :
    (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) := by
  have hq : ∀ s : ℝ, 0 ≤ (v ⬝ᵥ (M *ᵥ v)) * (s * s) + (2 * (u ⬝ᵥ (M *ᵥ v))) * s +
      (u ⬝ᵥ (M *ᵥ u)) := by
    intro s
    have h := form_nonneg hM (u + s • v)
    have e : (u + s • v) ⬝ᵥ (M *ᵥ (u + s • v)) = (v ⬝ᵥ (M *ᵥ v)) * (s * s) +
        (2 * (u ⬝ᵥ (M *ᵥ v))) * s + (u ⬝ᵥ (M *ᵥ u)) := by
      rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, form_symm hM v u]
      simp only [smul_eq_mul]
      ring
    rw [e] at h
    exact h
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

/-- A positive semidefinite form vanishing at `v` vanishes along `v`. -/
theorem mulVec_eq_zero_of_form {M : Matrix n n ℝ} (hM : M.PosSemidef) {v : n → ℝ}
    (hv : v ⬝ᵥ (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  have h := form_cs hM (M *ᵥ v) v
  rw [hv, mul_zero] at h
  have h2 : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
    nlinarith [sq_nonneg ((M *ᵥ v) ⬝ᵥ (M *ᵥ v))]
  exact dotProduct_self_eq_zero.mp h2

/-- The top Rayleigh quotient `ρ` of a positive semidefinite matrix is a root of
`det(ρ − M)`. -/
theorem rayleigh_attained [DecidableEq n] [Nonempty n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) :
    ∃ ρ : ℝ, (∀ v, v ⬝ᵥ (M *ᵥ v) ≤ ρ * (v ⬝ᵥ v)) ∧ (ρ • (1 : Matrix n n ℝ) - M).det = 0 := by
  let s : Set (n → ℝ) := {v | v ⬝ᵥ v = 1}
  have hcont : Continuous (fun v : n → ℝ => v ⬝ᵥ v) :=
    Continuous.dotProduct continuous_id continuous_id
  have hclosed : IsClosed s := isClosed_eq hcont continuous_const
  have hbdd : Bornology.IsBounded s := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have hi : v i * v i ≤ v ⬝ᵥ v :=
      single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j)) (mem_univ i)
    have hv1 : v ⬝ᵥ v = 1 := hv
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.mpr (hi.trans hv1.le)
  have hc : IsCompact s := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨i0⟩ := ‹Nonempty n›
  have hne : s.Nonempty := ⟨Pi.single i0 1, by simp [s]⟩
  have hf : ContinuousOn (fun v : n → ℝ => v ⬝ᵥ (M *ᵥ v)) s :=
    (Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const
      continuous_id)).continuousOn
  obtain ⟨v0, hv0, hmax⟩ := hc.exists_isMaxOn hne hf
  have hv01 : v0 ⬝ᵥ v0 = 1 := hv0
  set ρ := v0 ⬝ᵥ (M *ᵥ v0) with hρ
  have hall : ∀ v, v ⬝ᵥ (M *ᵥ v) ≤ ρ * (v ⬝ᵥ v) := by
    intro v
    by_cases hv : v ⬝ᵥ v = 0
    · have : v = 0 := dotProduct_self_eq_zero.mp hv
      subst this
      simp
    have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne
      (by simpa using dotProduct_self_star_nonneg v) (Ne.symm hv)
    set r := Real.sqrt (v ⬝ᵥ v)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r * r = v ⬝ᵥ v := Real.mul_self_sqrt hpos.le
    have hmem : r⁻¹ • v ∈ s := by
      show (r⁻¹ • v) ⬝ᵥ (r⁻¹ • v) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr2]
      field_simp
    have hm := hmax hmem
    simp only [Set.mem_setOf_eq] at hm
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hm
    have e : v ⬝ᵥ (M *ᵥ v) = (r * r) * (r⁻¹ * (r⁻¹ * v ⬝ᵥ (M *ᵥ v))) := by
      field_simp
    rw [e, ← hr2]
    exact mul_le_mul_of_nonneg_left hm (mul_self_nonneg r) |>.trans_eq (by ring)
  refine ⟨ρ, hall, ?_⟩
  have hpsd : (ρ • (1 : Matrix n n ℝ) - M).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · exact (isHermitian_one.smul (IsSelfAdjoint.all ρ)).sub hM.1
    · simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      linarith [hall x]
  have hzero : v0 ⬝ᵥ ((ρ • (1 : Matrix n n ℝ) - M) *ᵥ v0) = 0 := by
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hv01, mul_one]
    rw [hρ]
    ring
  have hk := mulVec_eq_zero_of_form hpsd hzero
  have hv0ne : v0 ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hv01
    exact zero_ne_one hv01
  exact exists_mulVec_eq_zero_iff.mp ⟨v0, hv0ne, hk⟩

end

/-! ### The largest trial -/

section
variable {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}

/-- A forced exit gives a fixed vector of the kernel: `det(1 − K) = P(X = ∅) = 0`. -/
theorem forced_fixed (h : Determinantal q X K) (hforce : ∀ w, q.mass w ≠ 0 → (X w).Nonempty) :
    ∃ u : E → ℝ, u ≠ 0 ∧ K *ᵥ u = u := by
  have h0 := h 0
  have hl : q.avg (fun w => ∏ e ∈ X w, (0 : E → ℝ) e) = 0 := by
    refine sum_eq_zero fun w _ => ?_
    by_cases hw : q.mass w = 0
    · rw [hw, zero_mul]
    · obtain ⟨e, he⟩ := hforce w hw
      show q.mass w * ∏ e ∈ X w, (0 : E → ℝ) e = 0
      rw [prod_eq_zero he (Pi.zero_apply e), mul_zero]
  rw [hl] at h0
  have hd : (1 - K).det = 0 := by
    rw [h0]
    congr 1
    rw [show diagonal (0 : E → ℝ) = 0 from diagonal_zero, zero_sub, Matrix.mul_neg, Matrix.mul_one,
      sub_eq_add_neg]
  obtain ⟨u, hu0, hu⟩ := exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨u, hu0, ?_⟩
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hu
  exact hu.symm

theorem diag_nonneg (hK : K.PosSemidef) (e : E) : 0 ≤ K e e := by
  have h := form_nonneg hK (Pi.single e 1)
  simpa [mulVec_single_one, single_dotProduct] using h

/-- The zero extension of a vector on `S`. -/
theorem sel_transpose_apply (S : Finset E) (v : S → ℝ) (e : E) :
    ((sel S)ᵀ *ᵥ v) e = if h : e ∈ S then v ⟨e, h⟩ else 0 := by
  simp only [mulVec, dotProduct, transpose_apply, sel, ite_mul, one_mul, zero_mul]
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

theorem sub_form (S : Finset E) (v : S → ℝ) :
    v ⬝ᵥ (sub K S *ᵥ v) = ((sel S)ᵀ *ᵥ v) ⬝ᵥ (K *ᵥ ((sel S)ᵀ *ᵥ v)) := by
  rw [← sel_mul_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- **The largest trial.** If an exit is forced and `K` is positive semidefinite, every
trial representation of `|X ∩ S|` has a parameter at least `1 − ∑_{e ∉ S} K_ee`. -/
theorem top_trial (h : Determinantal q X K) (hK : K.PosSemidef)
    (hforce : ∀ w, q.mass w ≠ 0 → (X w).Nonempty) (S : Finset E)
    {ι : Type} [Fintype ι] (a : ι → ℝ)
    (ha : generating q (fun w => (X w ∩ S).card) = trials a)
    (hpos : 0 < 1 - ∑ e ∈ univ \ S, K e e) :
    ∃ i, 1 - ∑ e ∈ univ \ S, K e e ≤ a i := by
  set c0 := 1 - ∑ e ∈ univ \ S, K e e with hc0
  obtain ⟨u, hu0, hu⟩ := forced_fixed h hforce
  set uu := u ⬝ᵥ u with huu_def
  have huu : 0 < uu := lt_of_le_of_ne (by simpa using dotProduct_self_star_nonneg u)
    (fun h' => hu0 (dotProduct_self_eq_zero.mp h'.symm))
  have hcoord : ∀ e, u e ^ 2 ≤ K e e * uu := by
    intro e
    have hc := form_cs hK (Pi.single e 1) u
    rw [hu] at hc
    simpa [mulVec_single_one, single_dotProduct, huu_def] using hc
  -- the restriction of `u` to `S`
  let wS : S → ℝ := fun s => u s
  set ws := (sel S)ᵀ *ᵥ wS with hws
  have hws_apply : ∀ e, ws e = if e ∈ S then u e else 0 := by
    intro e
    rw [hws, sel_transpose_apply]
    split <;> simp_all [wS]
  set σ := ∑ e ∈ S, u e ^ 2 with hσ
  have hwu : ws ⬝ᵥ u = σ := by
    simp only [dotProduct, hws_apply, ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun e _ => by ring
  have hww : wS ⬝ᵥ wS = σ := by
    simp only [dotProduct, wS]
    rw [hσ, ← sum_coe_sort S (fun e => u e ^ 2)]
    exact Fintype.sum_congr _ _ fun s => by ring
  have hsplit : uu = σ + ∑ e ∈ univ \ S, u e ^ 2 := by
    rw [huu_def, dotProduct, hσ, ← sum_sdiff (subset_univ S), add_comm]
    simp only [sq]
  have hσlow : c0 * uu ≤ σ := by
    have hs : ∑ e ∈ univ \ S, u e ^ 2 ≤ (∑ e ∈ univ \ S, K e e) * uu := by
      rw [sum_mul]
      exact sum_le_sum fun e _ => hcoord e
    rw [hc0]
    nlinarith [hs, hsplit]
  have hσpos : 0 < σ := lt_of_lt_of_le (mul_pos hpos huu) hσlow
  have hne : Nonempty S := by
    by_contra hS
    have hSe : S = ∅ := by
      rw [← not_nonempty_iff_eq_empty]
      rintro ⟨e, he⟩
      exact hS ⟨⟨e, he⟩⟩
    rw [hσ, hSe, sum_empty] at hσpos
    exact lt_irrefl _ hσpos
  obtain ⟨ρ, hall, hdet⟩ := rayleigh_attained (M := sub K S) (hK.submatrix ((↑) : S → E))
  have hcs := form_cs hK ws u
  rw [hu, hwu] at hcs
  have hform : ws ⬝ᵥ (K *ᵥ ws) ≤ ρ * σ := by
    rw [← sub_form, ← hww]
    exact hall wS
  -- σ² ≤ (wᵀKw)|u|² ≤ ρ σ |u|²
  have hρ : c0 ≤ ρ := by
    have h1 : σ ^ 2 ≤ ρ * σ * uu :=
      hcs.trans (mul_le_mul_of_nonneg_right hform huu.le) |>.trans_eq (by rw [← huu_def])
    have h2 : σ ≤ ρ * uu := by nlinarith
    nlinarith
  have hρpos : 0 < ρ := lt_of_lt_of_le hpos hρ
  -- the count polynomial vanishes at `1 − ρ⁻¹`
  have hzero : q.avg (fun w => (1 - ρ⁻¹) ^ (X w ∩ S).card) = 0 := by
    rw [count_avg h S]
    have hm : (1 : Matrix S S ℝ) + (1 - ρ⁻¹ - 1) • sub K S = ρ⁻¹ • (ρ • (1 : Matrix S S ℝ) - sub K S) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hρpos.ne', one_smul, show (1 - ρ⁻¹ - 1 : ℝ) = -ρ⁻¹ by ring,
        neg_smul, sub_eq_add_neg]
    rw [hm, det_smul, hdet, mul_zero]
  rw [← gen_eval, ha, trials_eval] at hzero
  obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp hzero
  refine ⟨i, ?_⟩
  have hai : a i = ρ := by
    have : a i * ρ⁻¹ = 1 := by linarith
    field_simp at this
    linarith
  rw [hai]
  exact hρ

/-- **The `b = 0` occupancy bound** `M ≤ p (1 − P(N = 0))` for a determinantal exit law with a
forced exit, for any designated set `S` whose count is a sum of independent trials. -/
theorem occupancy_det (h : Determinantal q X K) (hK : K.PosSemidef)
    (hforce : ∀ w, q.mass w ≠ 0 → (X w).Nonempty) (S : Finset E)
    (hind : IndependentSum q (fun w => (X w ∩ S).card))
    (hp : 2 ≤ q.avg (fun w => ((X w).card : ℝ))) :
    q.avg (fun w => ((X w ∩ S).card : ℝ)) ≤ q.avg (fun w => ((X w).card : ℝ)) *
      (1 - q.avg (fun w => if (X w ∩ S).card = 0 then (1:ℝ) else 0)) := by
  classical
  obtain ⟨ι, hfi, a, ha01, ha⟩ := hind
  set M := q.avg (fun w => ((X w ∩ S).card : ℝ)) with hMdef
  set p := q.avg (fun w => ((X w).card : ℝ)) with hpdef
  have hM : ∑ i, a i = M := by rw [← trials_mean, ← ha, gen_mean]
  have hP0 : q.avg (fun w => if (X w ∩ S).card = 0 then (1:ℝ) else 0) = probCount a 0 := by
    rw [← coefficient, ha, trials, probCount_eq_coeff]
  have hKS : M = ∑ e ∈ S, K e e := card_avg h S
  have hKU : p = ∑ e, K e e := by
    rw [hpdef, ← card_avg h univ]
    simp only [inter_univ]
  have hgap : ∑ e ∈ univ \ S, K e e = p - M := by
    rw [hKS, hKU, ← sum_sdiff (subset_univ S)]
    ring
  have hMp : M ≤ p := by
    rw [hKS, hKU]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun e _ _ => diag_nonneg hK e
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hM0 : M = 0 := by rw [← hM, univ_eq_empty, sum_empty]
    have hP1 : q.avg (fun w => if (X w ∩ S).card = 0 then (1:ℝ) else 0) ≤ 1 :=
      (q.avg_mono (g := fun _ => (1:ℝ)) fun w => by split <;> norm_num).trans_eq (q.avg_const 1)
    rw [hM0]
    exact mul_nonneg (by linarith) (by linarith)
  · rw [hP0]
    obtain ⟨i0⟩ := hι
    have hq1 : ∃ i1, 1 + M - p ≤ a i1 := by
      by_cases hc : 0 < 1 + M - p
      · have hc' : 0 < 1 - ∑ e ∈ univ \ S, K e e := by rw [hgap]; linarith
        obtain ⟨i, hi⟩ := top_trial h hK hforce S a ha hc'
        exact ⟨i, by rw [hgap] at hi; linarith⟩
      · exact ⟨i0, by linarith [(ha01 i0).1]⟩
    obtain ⟨i1, hi1⟩ := hq1
    exact Occupancy.occupancy_trials a ha01 i1 hp hM hMp hi1

end

end Reservations.Exterior.Spectral
