import Reservations.LayerTrials
import Reservations.LayerMean

/-!
# The three-exit layer of `draws` (Draft lines 1209–1264)

"Given `N = s` ... The child count is a sum in law of `s` independent Bernoulli trials"
(`layer_trials`, real stability) and "for three exits, these bounds and `μ_i ≤ a_i` give
`ν_i ≤ 3 − (min(M, 1.75) − a_i)₊`" (`three_layer_mean`, prefix coupling and the mode bound).

* `layer_three`: on the layer `N = 3` the child count is a sum of exactly three independent trials
  (padding `layer_trials` with zero trials), as a generating identity without division;
* `three_gen_mean`: the layer mass and the layer mean of such a law;
* `htri_of_layer`: the `triple` input of `Single.endpoint_hit` from a three-trial layer law and
  the conditional mean bound (via `triple_input`; a layer of mass zero is allowed);
* `draws_card`: every draw has `(n − 1) + 2` labels;
* `htri_draws`: the `triple` input for `Conditioned.draws`, for every determinantal kernel of the
  draw labels and every orthogonal diagonalization of the designated block, given `μ_i ≤ a_i`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset TSPGap Matrix
open Reservations.Exterior.Trees Reservations.Exterior.Trees.Count
open scoped Classical

section
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- **Three trials on the layer `N = 3`**: `layer_trials` padded with zero trials. -/
theorem layer_three (q : Law Ω) (Y : Ω → Finset ι) {r : ℕ}
    (hst : IsRealStable (genPoly (pushW q Y))) (hrank : ∀ w, q.mass w ≠ 0 → (Y w).card = r)
    (Sx C : Finset ι) (hC : C ⊆ Sx) (hs : 3 ≤ r) :
    ∃ x y z π : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ π ∧
      ∀ t : ℝ, q.avg (fun w => if (Y w ∩ Sx).card = 3 then t ^ (Y w ∩ C).card else 0) =
        π * ((1 - x + x * t) * (1 - y + y * t) * (1 - z + z * t)) := by
  obtain ⟨m, qv, π, hm, hπ, hq, hgen⟩ := layer_trials q Y hst hrank Sx C hC 3 hs
  interval_cases m
  · refine ⟨0, 0, 0, π, le_rfl, le_rfl, le_rfl, hπ, fun t => ?_⟩
    rw [hgen t]
    simp
  · refine ⟨qv 0, 0, 0, π, (hq 0).1, le_rfl, le_rfl, hπ, fun t => ?_⟩
    (rw [hgen t, Fin.prod_univ_one]) <;> ring
  · refine ⟨qv 0, qv 1, 0, π, (hq 0).1, (hq 1).1, le_rfl, hπ, fun t => ?_⟩
    (rw [hgen t, Fin.prod_univ_two]) <;> ring
  · refine ⟨qv 0, qv 1, qv 2, π, (hq 0).1, (hq 1).1, (hq 2).1, hπ, fun t => ?_⟩
    (rw [hgen t, Fin.prod_univ_three]) <;> ring

end

section
variable {Ω : Type} [Fintype Ω]

/-- The layer mass and the layer mean of a three-trial layer law. -/
theorem three_gen_mean (q : Law Ω) (n N : Ω → ℕ) (x y z π : ℝ)
    (hgen : ∀ t : ℝ, q.avg (fun w => if n w = 3 then t ^ N w else 0) =
      π * ((1 - x + x * t) * (1 - y + y * t) * (1 - z + z * t))) :
    q.avg (fun w => if n w = 3 then (1:ℝ) else 0) = π ∧
      q.avg (fun w => if n w = 3 then (N w : ℝ) else 0) = π * (x + y + z) := by
  let c : ℕ → ℝ := fun k => if k = 0 then (1 - x) * (1 - y) * (1 - z)
    else if k = 1 then x * (1 - y) * (1 - z) + (1 - x) * y * (1 - z) + (1 - x) * (1 - y) * z
    else if k = 2 then x * y * (1 - z) + x * (1 - y) * z + (1 - x) * y * z
    else x * y * z
  have hmatch : ∀ f : ℕ → ℝ, ∑ w ∈ (univ : Finset Ω),
      (q.mass w * (if n w = 3 then (1:ℝ) else 0)) * f (N w) =
      ∑ k ∈ range 4, (π * c k) * f k := by
    apply sum_eq_of_gen
    intro t
    have e : ∑ w ∈ (univ : Finset Ω), q.mass w * (if n w = 3 then (1:ℝ) else 0) * t ^ N w =
        q.avg (fun w => if n w = 3 then t ^ N w else 0) := by
      unfold Law.avg
      exact sum_congr rfl fun w _ => by by_cases hn : n w = 3 <;> simp [hn]
    rw [e, hgen t]
    simp only [sum_range_succ, sum_range_zero, c]
    norm_num
    ring
  constructor
  · have h := hmatch (fun _ => 1)
    simp only [mul_one, sum_range_succ, sum_range_zero, c] at h
    unfold Law.avg
    rw [h]
    norm_num
    ring
  · have h := hmatch (fun k => (k : ℝ))
    simp only [sum_range_succ, sum_range_zero, c] at h
    unfold Law.avg
    rw [show (∑ w, q.mass w * (if n w = 3 then (N w : ℝ) else 0)) =
        ∑ w, q.mass w * (if n w = 3 then (1:ℝ) else 0) * (N w : ℝ) from
      sum_congr rfl fun w _ => by by_cases hn : n w = 3 <;> simp [hn], h]
    norm_num
    ring

/-- **The `triple` input from a three-trial layer law and the conditional mean bound.** -/
theorem htri_of_layer {I : Type} (q : Law Ω) (N : Ω → I → ℕ) (n : Ω → ℕ) (M : ℝ) (a : I → ℝ)
    (i : I) (ha : 0 ≤ a i) (x y z π : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hgen : ∀ t : ℝ, q.avg (fun w => if n w = 3 then t ^ N w i else 0) =
      π * ((1 - x + x * t) * (1 - y + y * t) * (1 - z + z * t)))
    (hmean : q.avg (fun w => if n w = 3 then (N w i : ℝ) else 0) ≤
      q.avg (fun w => if n w = 3 then (1:ℝ) else 0) * Single.three M (a i)) :
    q.avg (fun w => Single.tripleError (N w) M a i (n w)) ≤ 0 := by
  obtain ⟨h1, h2⟩ := three_gen_mean q n (fun w => N w i) x y z π hgen
  rw [h1, h2] at hmean
  have hthree : 0 ≤ Single.three M (a i) := by
    unfold Single.three
    have : min M 1.75 - a i ≤ 1.75 := by linarith [min_le_right M 1.75]
    have : max 0 (min M 1.75 - a i) ≤ 1.75 := max_le (by norm_num) this
    linarith
  have hπ : 0 ≤ π := by
    rw [← h1]
    exact sum_nonneg fun w _ => mul_nonneg (q.nonneg w) (by dsimp only; split <;> norm_num)
  rcases hπ.eq_or_lt with h0 | hpos
  · refine triple_input q N n M a i 0 0 0 0 le_rfl le_rfl le_rfl (by simpa using hthree)
      (fun t => ?_)
    rw [hgen t, ← h0]
    ring
  · have hv : x + y + z ≤ Single.three M (a i) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact triple_input q N n M a i x y z π hx hy hz hv hgen

end

/-! ### `Conditioned.draws` -/

section
variable {n : ℕ} {x : Vec (n+1)}

/-- Every draw has `(n − 1) + 2` labels. -/
theorem draws_card (z : Triple n) : (drawSet z).card = (n - 1) + 2 := by
  unfold drawSet
  rw [card_disjSum, card_disjSum, card_singleton, card_singleton,
    (mem_treeFamily.mp z.1.1.2).2.1]

/-- **The `triple` input for `draws`**: for every determinantal kernel of the draw labels and
every orthogonal diagonalization of the designated block, `μ_i ≤ a_i` (`a_i ≥ 0`) gives
`E[tripleError] ≤ 0` at every child of the sublist. -/
theorem htri_draws (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))
    (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    {I : Type} [DecidableEq I] (S : Finset I) (N : Triple n → I → ℕ)
    (K : Matrix ((Edge n ⊕ RootLabel n) ⊕ RootLabel n) ((Edge n ⊕ RootLabel n) ⊕ RootLabel n) ℝ)
    (hdet : Determinantal (Conditioned.draws P hx ν hp) drawSet K)
    (Sx : Finset ((Edge n ⊕ RootLabel n) ⊕ RootLabel n))
    (C : I → Finset ((Edge n ⊕ RootLabel n) ⊕ RootLabel n)) (hC : ∀ i ∈ S, C i ⊆ Sx)
    (hdisj : (S : Set I).PairwiseDisjoint C) (hcover : Sx = S.biUnion C)
    (hcount : ∀ w, ∀ i ∈ S, N w i = (drawSet w ∩ C i).card)
    (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1)
    (hV : Vᵀ * V = 1) (hK : sub K Sx = V * diagonal lam * Vᵀ) (a : I → ℝ)
    (ha0 : ∀ i ∈ S, 0 ≤ a i)
    (ha : ∀ i ∈ S, (Conditioned.draws P hx ν hp).avg (fun w => (N w i : ℝ)) ≤ a i) :
    ∀ i ∈ S, (Conditioned.draws P hx ν hp).avg (fun w => Single.tripleError (N w)
      (∑ k ∈ S, (Conditioned.draws P hx ν hp).avg (fun w => (N w k : ℝ))) a i
      (∑ k ∈ S, N w k)) ≤ 0 := by
  intro i hi
  set q := Conditioned.draws P hx ν hp with hqdef
  have hsum : ∀ w, ∑ k ∈ S, N w k = (drawSet w ∩ Sx).card := by
    intro w
    rw [hcover, inter_biUnion, card_biUnion]
    · exact sum_congr rfl fun k hk => hcount w k hk
    · intro k hk l hl' hkl
      exact Disjoint.mono inter_subset_right inter_subset_right (hdisj hk hl' hkl)
  have hmean := three_layer_mean q S N drawSet K hdet Sx C hC hdisj hcover hcount V lam hl hV hK
    a ha i hi
  by_cases hr : 3 ≤ (n - 1) + 2
  · obtain ⟨x', y', z', π, hx', hy', hz', -, hgen⟩ := layer_three q drawSet
      (draws_stable P hx ν hν hP hp) (fun w _ => draws_card w) Sx (C i) (hC i hi) hr
    refine htri_of_layer q N (fun w => ∑ k ∈ S, N w k) _ a i (ha0 i hi) x' y' z' π hx' hy' hz'
      (fun t => ?_) hmean
    rw [← hgen t]
    congr 1
    funext w
    rw [hsum w, hcount w i hi]
  · have h0 : ∀ w, ∑ k ∈ S, N w k ≠ 3 := by
      intro w h
      rw [hsum w] at h
      have := card_le_card (inter_subset_left : drawSet w ∩ Sx ⊆ drawSet w)
      rw [draws_card] at this
      omega
    refine le_of_eq (sum_eq_zero fun w _ => ?_)
    show q.mass w * Single.tripleError (N w) _ a i (∑ k ∈ S, N w k) = 0
    unfold Single.tripleError
    rw [ite_eq_right_iff.mpr (fun h => absurd h (h0 w)), mul_zero]

end

end Reservations.Exterior.Spectral
