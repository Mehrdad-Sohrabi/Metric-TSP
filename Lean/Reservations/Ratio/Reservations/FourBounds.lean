import Reservations.FourMean

/-!
# The draft's bounds `ν_i ≤ D − u_i`, `ν_i + ν_j ≤ D − u_i − u_j` (Draft lines 1273–1279)

"For four put `D = 4 − (min(M, 2.60) − 2)₊` and `u_i = (min(M, 2) − 1 − a_i)₊`. Then
`ν_i ≤ D − u_i` and `ν_i + ν_j ≤ D − u_i − u_j` for `i ≠ j`. For `M ≥ 2` use the increase bound
above with `μ_i ≤ a_i`. Below two use also the trivial bound four when no `u` is positive, and
`μ_j ≤ 1` when just `u_i` is positive."

Here `D = Single.four M`, `u_i = Single.unspent M (a_i)`, stated without division by
`P(N = 4)`: `four_nu_bounds` (with `0 ≤ a_i`, `μ_i ≤ a_i ≤ 1`), from `four_set_mean` applied to
one child and to the union of two, and the trivial bound `4`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix

/-- The arithmetic for one child: `min(4, μ_i + inc(M)) ≤ D − u_i`. -/
theorem four_one (M mi ai : ℝ) (hmi : 0 ≤ mi) (hma : mi ≤ ai) (ha1 : ai ≤ 1) (hMm : mi ≤ M) :
    (min 4 (mi + (if M ≤ 16/5 then 4 - M else 7/5))) ≤
      Single.four M - Single.unspent M ai := by
  have hX4 := min_le_left 4 (mi + (if M ≤ 16/5 then 4 - M else 7/5))
  have hXm := min_le_right 4 (mi + (if M ≤ 16/5 then 4 - M else 7/5))
  generalize min 4 (mi + (if M ≤ 16/5 then 4 - M else 7/5)) = X at hX4 hXm ⊢
  have hu1 : max 0 ((2:ℝ) - 1 - ai) = 1 - ai := by rw [max_eq_right (by linarith)]; ring
  unfold Single.four Single.unspent
  split_ifs at hXm with hM
  · rcases le_or_gt M 2 with h2 | h2
    · rw [min_eq_left (by linarith : M ≤ 2.60), min_eq_left h2,
        max_eq_left (by linarith : M - 2 ≤ 0)]
      rcases le_or_gt (M - 1 - ai) 0 with hu | hu
      · rw [max_eq_left hu]; linarith
      · rw [max_eq_right hu.le]; linarith
    · rw [min_eq_right h2.le, hu1]
      rcases le_or_gt M 2.60 with h26 | h26
      · rw [min_eq_left h26, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h26.le, max_eq_right (by norm_num)]; linarith
  · push Not at hM
    rw [min_eq_right (by linarith : (2.60:ℝ) ≤ M), min_eq_right (by linarith : (2:ℝ) ≤ M),
      max_eq_right (by norm_num : (0:ℝ) ≤ 2.60 - 2), hu1]
    linarith

/-- The arithmetic for two children: `min(4, μ_i + μ_j + inc(M)) ≤ D − u_i − u_j`. -/
theorem four_two (M mi mj ai aj : ℝ) (hmi : 0 ≤ mi) (hmj : 0 ≤ mj) (hai : mi ≤ ai)
    (haj : mj ≤ aj) (ha1 : ai ≤ 1) (hb1 : aj ≤ 1) (hMm : mi + mj ≤ M) :
    (min 4 (mi + mj + (if M ≤ 16/5 then 4 - M else 7/5))) ≤
      Single.four M - Single.unspent M ai - Single.unspent M aj := by
  have hX4 := min_le_left 4 (mi + mj + (if M ≤ 16/5 then 4 - M else 7/5))
  have hXm := min_le_right 4 (mi + mj + (if M ≤ 16/5 then 4 - M else 7/5))
  generalize min 4 (mi + mj + (if M ≤ 16/5 then 4 - M else 7/5)) = X at hX4 hXm ⊢
  have hu1 : max 0 ((2:ℝ) - 1 - ai) = 1 - ai := by rw [max_eq_right (by linarith)]; ring
  have hv1 : max 0 ((2:ℝ) - 1 - aj) = 1 - aj := by rw [max_eq_right (by linarith)]; ring
  unfold Single.four Single.unspent
  split_ifs at hXm with hM
  · rcases le_or_gt M 2 with h2 | h2
    · rw [min_eq_left (by linarith : M ≤ 2.60), min_eq_left h2,
        max_eq_left (by linarith : M - 2 ≤ 0)]
      rcases le_or_gt (M - 1 - ai) 0 with hu | hu <;>
        rcases le_or_gt (M - 1 - aj) 0 with hv | hv
      · rw [max_eq_left hu, max_eq_left hv]; linarith
      · rw [max_eq_left hu, max_eq_right hv.le]; linarith
      · rw [max_eq_right hu.le, max_eq_left hv]; linarith
      · rw [max_eq_right hu.le, max_eq_right hv.le]; linarith
    · rw [min_eq_right h2.le, hu1, hv1]
      rcases le_or_gt M 2.60 with h26 | h26
      · rw [min_eq_left h26, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h26.le, max_eq_right (by norm_num)]; linarith
  · push Not at hM
    rw [min_eq_right (by linarith : (2.60:ℝ) ≤ M), min_eq_right (by linarith : (2:ℝ) ≤ M),
      max_eq_right (by norm_num : (0:ℝ) ≤ 2.60 - 2), hu1, hv1]
    linarith

section law
variable {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]

/-- The layer mean of a set of designated exits is at most `P(N = 4) min(4, μ' + inc(M))`. -/
theorem four_set_min (q : Law Ω) (X : Ω → Finset E) (K : Matrix E E ℝ)
    (hdet : Determinantal q X K) (Sx : Finset E) (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ)
    (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1) (hV : Vᵀ * V = 1) (hK : sub K Sx = V * diagonal lam * Vᵀ)
    (C' : Finset E) (hC' : C' ⊆ Sx) :
    q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ C').card : ℝ) else 0) ≤
      q.avg (fun w => if (X w ∩ Sx).card = 4 then (1:ℝ) else 0) *
        min 4 (q.avg (fun w => ((X w ∩ C').card : ℝ)) +
          (if q.avg (fun w => ((X w ∩ Sx).card : ℝ)) ≤ 16/5 then
            4 - q.avg (fun w => ((X w ∩ Sx).card : ℝ)) else 7/5)) := by
  have h1 := four_set_mean q X K hdet Sx V lam hl hV hK C' hC'
  have h2 : q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ C').card : ℝ) else 0) ≤
      q.avg (fun w => if (X w ∩ Sx).card = 4 then (1:ℝ) else 0) * 4 := by
    rw [mul_comm, ← q.avg_smul]
    refine q.avg_mono fun w => ?_
    split_ifs with h
    · have : (X w ∩ C').card ≤ (X w ∩ Sx).card :=
        card_le_card (inter_subset_inter_left hC')
      rw [h] at this
      have : ((X w ∩ C').card : ℝ) ≤ 4 := by exact_mod_cast this
      linarith
    · simp
  rcases min_choice 4 (q.avg (fun w => ((X w ∩ C').card : ℝ)) +
      (if q.avg (fun w => ((X w ∩ Sx).card : ℝ)) ≤ 16/5 then
        4 - q.avg (fun w => ((X w ∩ Sx).card : ℝ)) else 7/5)) with hm | hm <;> rw [hm]
  · exact h2
  · exact h1

/-- **`ν_i ≤ D − u_i` and `ν_i + ν_j ≤ D − u_i − u_j`** (unnormalized), for a determinantal law
with an orthogonal diagonalization on the designated exits of disjoint children, when
`0 ≤ a_i`, `μ_i ≤ a_i ≤ 1`. -/
theorem four_nu_bounds {I : Type} [DecidableEq I] (q : Law Ω) (S : Finset I) (N : Ω → I → ℕ)
    (X : Ω → Finset E) (K : Matrix E E ℝ) (hdet : Determinantal q X K) (Sx : Finset E)
    (C : I → Finset E) (hC : ∀ i ∈ S, C i ⊆ Sx) (hdisj : (S : Set I).PairwiseDisjoint C)
    (hcover : Sx = S.biUnion C) (hcount : ∀ w, ∀ i ∈ S, N w i = (X w ∩ C i).card)
    (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1)
    (hV : Vᵀ * V = 1) (hK : sub K Sx = V * diagonal lam * Vᵀ) (a : I → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ q.avg (fun w => (N w i : ℝ)) ≤ a i ∧ a i ≤ 1) :
    let M := ∑ k ∈ S, q.avg (fun w => (N w k : ℝ))
    let π := q.avg (fun w => if (∑ k ∈ S, N w k) = 4 then (1:ℝ) else 0)
    (∀ i ∈ S, q.avg (fun w => if (∑ k ∈ S, N w k) = 4 then (N w i : ℝ) else 0) ≤
      π * (Single.four M - Single.unspent M (a i))) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      q.avg (fun w => if (∑ k ∈ S, N w k) = 4 then (N w i : ℝ) + N w j else 0) ≤
        π * (Single.four M - Single.unspent M (a i) - Single.unspent M (a j))) := by
  intro M π
  have hsum : ∀ w, ∑ k ∈ S, N w k = (X w ∩ Sx).card := by
    intro w
    rw [hcover, inter_biUnion, card_biUnion]
    · exact sum_congr rfl fun k hk => hcount w k hk
    · intro k hk l hl' hkl
      exact Disjoint.mono inter_subset_right inter_subset_right (hdisj hk hl' hkl)
  have hM : M = q.avg (fun w => ((X w ∩ Sx).card : ℝ)) := by
    show ∑ k ∈ S, q.avg (fun w => (N w k : ℝ)) = _
    rw [← q.avg_sum S (fun k w => (N w k : ℝ))]
    congr 1
    funext w
    rw [← hsum w, Nat.cast_sum]
  have hπ : π = q.avg (fun w => if (X w ∩ Sx).card = 4 then (1:ℝ) else 0) := by
    show q.avg _ = _
    congr 1
    funext w
    rw [hsum w]
  have hπ0 : 0 ≤ π := sum_nonneg fun w _ => mul_nonneg (q.nonneg w) (by
    dsimp only; split <;> norm_num)
  have hm0 : ∀ k, 0 ≤ q.avg (fun w => (N w k : ℝ)) := fun k =>
    sum_nonneg fun w _ => mul_nonneg (q.nonneg w) (Nat.cast_nonneg _)
  have hMge : ∀ T ⊆ S, ∑ k ∈ T, q.avg (fun w => (N w k : ℝ)) ≤ M := fun T hT =>
    sum_le_sum_of_subset_of_nonneg hT fun k _ _ => hm0 k
  constructor
  · intro i hi
    have h := four_set_min q X K hdet Sx V lam hl hV hK (C i) (hC i hi)
    have e1 : q.avg (fun w => if (∑ k ∈ S, N w k) = 4 then (N w i : ℝ) else 0) =
        q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ C i).card : ℝ) else 0) := by
      congr 1
      funext w
      rw [hsum w, hcount w i hi]
    have e2 : q.avg (fun w => ((X w ∩ C i).card : ℝ)) = q.avg (fun w => (N w i : ℝ)) := by
      congr 1
      funext w
      rw [hcount w i hi]
    rw [e1, hπ]
    rw [e2, ← hM, ← hπ] at h
    rw [← hπ]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hπ0)
    have hMi := hMge {i} (singleton_subset_iff.mpr hi)
    rw [sum_singleton] at hMi
    exact four_one M _ (a i) (hm0 i) (ha i hi).2.1 (ha i hi).2.2 hMi
  · intro i hi j hj hij
    have hsub : C i ∪ C j ⊆ Sx := union_subset (hC i hi) (hC j hj)
    have hd : Disjoint (C i) (C j) := hdisj hi hj hij
    have h := four_set_min q X K hdet Sx V lam hl hV hK (C i ∪ C j) hsub
    have hcard : ∀ w, ((X w ∩ (C i ∪ C j)).card : ℝ) = (N w i : ℝ) + N w j := by
      intro w
      rw [hcount w i hi, hcount w j hj, inter_union_distrib_left,
        card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hd)]
      push_cast
      ring
    have e1 : q.avg (fun w => if (∑ k ∈ S, N w k) = 4 then (N w i : ℝ) + N w j else 0) =
        q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ (C i ∪ C j)).card : ℝ) else 0) := by
      congr 1
      funext w
      rw [hsum w, hcard w]
    have e2 : q.avg (fun w => ((X w ∩ (C i ∪ C j)).card : ℝ)) =
        q.avg (fun w => (N w i : ℝ)) + q.avg (fun w => (N w j : ℝ)) := by
      rw [← q.avg_add]
      congr 1
      funext w
      exact hcard w
    rw [e1]
    rw [e2, ← hM, ← hπ] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hπ0)
    have hMij := hMge {i, j} (by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk'
      · exact hi
      · rw [mem_singleton.mp hk']; exact hj)
    rw [sum_pair hij] at hMij
    exact four_two M _ _ (a i) (a j) (hm0 i) (hm0 j) (ha i hi).2.1 (ha j hj).2.1 (ha i hi).2.2
      (ha j hj).2.2 hMij

end law

end Reservations.Exterior.Spectral
