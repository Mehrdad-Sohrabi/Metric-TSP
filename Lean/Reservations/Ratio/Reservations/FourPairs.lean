import Reservations.FourCover

/-!
# The four-exit layer from the pair-conditioned laws (Draft lines 1280–1293)

"Given this pair and `N = 4`, the remaining means `ν'_j ≤ ν_j` give expected payment at most
`A_i^* ∑_j (ν'_j)²/(2ν_j) ≤ A_i^*` by the two-trial law, omitting zero denominators."

For an ordered pair `(e, f)` of exits, unnormalized on the layer `N = 4`:
`pairZ = P(N = 4, e, f ∈ X)`, `pairM C = E[|(X ∩ C) ∖ {e, f}|; N = 4, e, f ∈ X]`,
`pairT C = P(N = 4, e, f ∈ X, |(X ∩ C) ∖ {e, f}| = 2)`.

`four_of_pairs`: `E[fourError] ≤ 0` from
* the conditional-mean bounds `ν_i ≤ D − u_i`, `ν_i + ν_j ≤ D − u_i − u_j` (`four_nu_bounds`);
* (P1) the two-trial law of the pair-conditioned law: `4 pairT · pairZ ≤ pairM²`;
* (P2) `ν'_j ≤ ν_j`, cross-multiplied: `pairM · P(N = 4) ≤ pairZ · ν_j`;
via the covering `cover_point` at every outcome.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset

section law
variable {Ω E I : Type} [Fintype Ω] [DecidableEq E] [DecidableEq I]

/-- `P(N = 4, e, f ∈ X)`. -/
def pairZ (q : Law Ω) (X : Ω → Finset E) (Sx : Finset E) (e f : E) : ℝ :=
  q.avg (fun w => if (X w ∩ Sx).card = 4 ∧ e ∈ X w ∧ f ∈ X w then (1:ℝ) else 0)

/-- `E[|(X ∩ C) ∖ {e, f}|; N = 4, e, f ∈ X]`. -/
def pairM (q : Law Ω) (X : Ω → Finset E) (Sx : Finset E) (e f : E) (C : Finset E) : ℝ :=
  q.avg (fun w => if (X w ∩ Sx).card = 4 ∧ e ∈ X w ∧ f ∈ X w then
    (((X w ∩ C) \ {e, f}).card : ℝ) else 0)

/-- `P(N = 4, e, f ∈ X, |(X ∩ C) ∖ {e, f}| = 2)`. -/
def pairT (q : Law Ω) (X : Ω → Finset E) (Sx : Finset E) (e f : E) (C : Finset E) : ℝ :=
  q.avg (fun w => if (X w ∩ Sx).card = 4 ∧ e ∈ X w ∧ f ∈ X w then
    (if ((X w ∩ C) \ {e, f}).card = 2 then (1:ℝ) else 0) else 0)

theorem avg_nonneg' (q : Law Ω) {g : Ω → ℝ} (h : ∀ w, 0 ≤ g w) : 0 ≤ q.avg g :=
  sum_nonneg fun w _ => mul_nonneg (q.nonneg w) (h w)

/-- The per-pair estimate: `∑_j (P(N=4)/ν_j) pairT_j ≤ ∑_j pairM_j / 4`. -/
theorem pair_term {π ν T Z m : ℝ} (hπ : 0 ≤ π) (hν : 0 ≤ ν) (hT : 0 ≤ T) (hTZ : T ≤ Z)
    (hm : 0 ≤ m) (hνπ : ν ≤ 4 * π) (h1 : 4 * T * Z ≤ m ^ 2) (h2 : m * π ≤ Z * ν) :
    1 / (ν / π) * T ≤ m / 4 := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; linarith
  have hπpos : 0 < π := by linarith
  rw [one_div_div]
  rcases (hT.trans hTZ).eq_or_lt with hZ0 | hZpos
  · have : T = 0 := le_antisymm (hTZ.trans hZ0.symm.le) hT
    rw [this, mul_zero]; linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
  have h3 : 4 * π * T * Z ≤ m * ν * Z := by nlinarith [mul_le_mul_of_nonneg_left h2 hm]
  nlinarith [h3]

/-- **`E[fourError] ≤ 0` from the pair-conditioned laws.** -/
theorem four_of_pairs (q : Law Ω) (S : Finset I) (N : Ω → I → ℕ) (X : Ω → Finset E)
    (Sx : Finset E) (C : I → Finset E) (hC : ∀ i ∈ S, C i ⊆ Sx)
    (hdisj : (S : Set I).PairwiseDisjoint C) (hcover : Sx = S.biUnion C)
    (hcount : ∀ w, ∀ i ∈ S, N w i = (X w ∩ C i).card) (M : ℝ) (a : I → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1)
    (hν1 : ∀ i ∈ S, q.avg (fun w => if (∑ k ∈ S, N w k) = 4 then (N w i : ℝ) else 0) ≤
      q.avg (fun w => if (∑ k ∈ S, N w k) = 4 then (1:ℝ) else 0) *
        (Single.four M - Single.unspent M (a i)))
    (hν2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      q.avg (fun w => if (∑ k ∈ S, N w k) = 4 then (N w i : ℝ) + N w j else 0) ≤
        q.avg (fun w => if (∑ k ∈ S, N w k) = 4 then (1:ℝ) else 0) *
          (Single.four M - Single.unspent M (a i) - Single.unspent M (a j)))
    (hP1 : ∀ i ∈ S, ∀ e ∈ C i, ∀ f ∈ C i, e ≠ f → ∀ j ∈ S,
      4 * pairT q X Sx e f (C j) * pairZ q X Sx e f ≤ pairM q X Sx e f (C j) ^ 2)
    (hP2 : ∀ i ∈ S, ∀ e ∈ C i, ∀ f ∈ C i, e ≠ f → ∀ j ∈ S,
      pairM q X Sx e f (C j) * q.avg (fun w => if (X w ∩ Sx).card = 4 then (1:ℝ) else 0) ≤
        pairZ q X Sx e f *
          q.avg (fun w => if (X w ∩ Sx).card = 4 then ((X w ∩ C j).card : ℝ) else 0)) :
    q.avg (fun w => Single.fourError S (N w) M a (∑ k ∈ S, N w k)) ≤ 0 := by
  have hsum : ∀ w, ∑ k ∈ S, N w k = (X w ∩ Sx).card := by
    intro w
    rw [hcover, inter_biUnion, card_biUnion]
    · exact sum_congr rfl fun k hk => hcount w k hk
    · intro k hk l hl' hkl
      exact Disjoint.mono inter_subset_right inter_subset_right (hdisj hk hl' hkl)
  set D := Single.four M with hDdef
  set u : I → ℝ := fun i => Single.unspent M (a i) with hudef
  set π := q.avg (fun w => if (X w ∩ Sx).card = 4 then (1:ℝ) else 0) with hπdef
  set ν : I → ℝ := fun j => q.avg (fun w => if (X w ∩ Sx).card = 4 then
    ((X w ∩ C j).card : ℝ) else 0) with hνdef
  set x : I → ℝ := fun j => ν j / π with hxdef
  have hD : 0 < D := by
    rw [hDdef]; unfold Single.four
    have : max 0 (min M 2.60 - 2) ≤ 0.60 := max_le (by norm_num) (by
      linarith [min_le_right M 2.60])
    linarith
  have hD34 : (3.4:ℝ) ≤ D := by
    rw [hDdef]; unfold Single.four
    have : max 0 (min M 2.60 - 2) ≤ 0.60 := max_le (by norm_num) (by
      linarith [min_le_right M 2.60])
    linarith
  have hu0 : ∀ i ∈ S, 0 ≤ u i := fun i _ => le_max_left _ _
  have hu1 : ∀ i ∈ S, u i ≤ 1 := fun i hi => max_le (by norm_num) (by
    linarith [min_le_right M 2, (ha i hi).1])
  have hu3 : ∀ i ∈ S, 3 * u i ≤ D := fun i hi => by linarith [hu1 i hi]
  have hπ0 : 0 ≤ π := avg_nonneg' q fun w => by split <;> norm_num
  have hν0 : ∀ j, 0 ≤ ν j := fun j => avg_nonneg' q fun w => by
    split
    · exact Nat.cast_nonneg _
    · exact le_rfl
  have hνπ : ∀ j ∈ S, ν j ≤ 4 * π := by
    intro j hj
    show q.avg _ ≤ 4 * q.avg _
    rw [← q.avg_smul]
    refine q.avg_mono fun w => ?_
    split_ifs with h
    · have : (X w ∩ C j).card ≤ (X w ∩ Sx).card :=
        card_le_card (inter_subset_inter_left (hC j hj))
      rw [h] at this
      have : ((X w ∩ C j).card : ℝ) ≤ 4 := by exact_mod_cast this
      linarith
    · simp
  -- the conditional-mean bounds, normalized
  have hπeq : q.avg (fun w => if (∑ k ∈ S, N w k) = 4 then (1:ℝ) else 0) = π := by
    rw [hπdef]; congr 1; funext w; rw [hsum w]
  have hν1' : ∀ i ∈ S, ν i ≤ π * (D - u i) := by
    intro i hi
    have h := hν1 i hi
    rw [hπeq] at h
    refine le_of_eq_of_le ?_ h
    show q.avg _ = q.avg _
    congr 1; funext w; rw [hsum w, hcount w i hi]
  have hν2' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ν i + ν j ≤ π * (D - u i - u j) := by
    intro i hi j hj hij
    have h := hν2 i hi j hj hij
    rw [hπeq] at h
    refine le_of_eq_of_le ?_ h
    show q.avg _ + q.avg _ = q.avg _
    rw [← q.avg_add]
    congr 1; funext w; rw [hsum w, hcount w i hi, hcount w j hj]
    split_ifs <;> simp
  -- the payment at one outcome
  let pay : Ω → ℝ := fun w => ∑ i ∈ S, 2 * ((D - u i) ^ 2 / (16 * D)) *
    ∑ p ∈ (X w ∩ C i).offDiag, ∑ j ∈ S,
      (1 / x j) * (if ((X w ∩ C j) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0)
  have hpay0 : ∀ w, 0 ≤ pay w := by
    intro w
    refine sum_nonneg fun i hi => mul_nonneg (by positivity) (sum_nonneg fun p _ =>
      sum_nonneg fun j hj => mul_nonneg (one_div_nonneg.mpr ?_) (by split <;> norm_num))
    exact div_nonneg (hν0 j) hπ0
  -- covering on the support
  have hcov : ∀ w, q.mass w * (if (X w ∩ Sx).card = 4 then
      (if (Single.singles S (N w)).card = 0 then (1:ℝ) else 0) else 0) ≤
      q.mass w * (if (X w ∩ Sx).card = 4 then pay w else 0) := by
    intro w
    by_cases hw : q.mass w = 0
    · rw [hw, zero_mul, zero_mul]
    have hwpos : 0 < q.mass w := lt_of_le_of_ne (q.nonneg w) (Ne.symm hw)
    refine mul_le_mul_of_nonneg_left ?_ (q.nonneg w)
    split_ifs with h4 hs
    · -- no singles: the covering
      have hns : ∀ k ∈ S, (X w ∩ C k).card ≠ 1 := by
        intro k hk h1
        have : k ∈ Single.singles S (N w) := by
          unfold Single.singles
          rw [mem_filter]
          exact ⟨hk, by rw [hcount w k hk]; exact h1⟩
        rw [card_eq_zero] at hs
        rw [hs] at this
        exact absurd this (notMem_empty k)
      have hY : ∑ k ∈ S, (X w ∩ C k).card = 4 := by
        rw [← h4, ← hsum w]
        exact sum_congr rfl fun k hk => (hcount w k hk).symm
      have hπpos : 0 < π := by
        have := single_le_sum (f := fun w' => q.mass w' *
          (if (X w' ∩ Sx).card = 4 then (1:ℝ) else 0)) (fun w' _ => mul_nonneg (q.nonneg w')
            (by split <;> norm_num)) (mem_univ w)
        simp only [h4, if_true, mul_one] at this
        exact lt_of_lt_of_le hwpos this
      refine cover_point S C hdisj (X w) hY hns D u x hD hu3
        (fun i _ => div_nonneg (hν0 i) hπ0) (fun i hi hpos => ?_)
        (fun i hi => ?_) (fun i hi j hj hij => ?_)
      · refine div_pos ?_ hπpos
        have := single_le_sum (f := fun w' => q.mass w' *
          (if (X w' ∩ Sx).card = 4 then ((X w' ∩ C i).card : ℝ) else 0))
          (fun w' _ => mul_nonneg (q.nonneg w') (by split <;> [exact Nat.cast_nonneg _;
            exact le_rfl])) (mem_univ w)
        simp only [h4, if_true] at this
        have hc : (0:ℝ) < (X w ∩ C i).card := by exact_mod_cast hpos
        exact lt_of_lt_of_le (mul_pos hwpos hc) this
      · rw [div_le_iff₀ hπpos]; linarith [hν1' i hi]
      · show ν i / π + ν j / π ≤ D - u i - u j
        rw [← add_div, div_le_iff₀ hπpos]; linarith [hν2' i hi j hj hij]
    · exact hpay0 w
    · exact le_rfl
  -- the expected payment of one child
  have hchild : ∀ i ∈ S, q.avg (fun w => if (X w ∩ Sx).card = 4 then
      ∑ p ∈ (X w ∩ C i).offDiag, ∑ j ∈ S,
        (1 / x j) * (if ((X w ∩ C j) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0) else 0) ≤
      q.avg (fun w => if (X w ∩ Sx).card = 4 then
        ((Single.ordered (X w ∩ C i).card : ℕ) : ℝ) / 2 else 0) := by
    intro i hi
    -- interchange: pairs of child `i`
    have hfilter : ∀ w, (X w ∩ C i).offDiag =
        (C i).offDiag.filter (fun p => p.1 ∈ X w ∧ p.2 ∈ X w) := by
      intro w
      ext p
      simp only [mem_offDiag, mem_filter, mem_inter]
      tauto
    have hL : q.avg (fun w => if (X w ∩ Sx).card = 4 then
        ∑ p ∈ (X w ∩ C i).offDiag, ∑ j ∈ S,
          (1 / x j) * (if ((X w ∩ C j) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0) else 0) =
        ∑ p ∈ (C i).offDiag, ∑ j ∈ S, (1 / x j) * pairT q X Sx p.1 p.2 (C j) := by
      have : ∀ p ∈ (C i).offDiag, ∑ j ∈ S, (1 / x j) * pairT q X Sx p.1 p.2 (C j) =
          q.avg (fun w => ∑ j ∈ S, (1 / x j) * (if (X w ∩ Sx).card = 4 ∧ p.1 ∈ X w ∧
            p.2 ∈ X w then (if ((X w ∩ C j) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0)
            else 0)) := by
        intro p _
        rw [q.avg_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [q.avg_smul]
        rfl
      rw [sum_congr rfl this, ← q.avg_sum]
      congr 1
      funext w
      rw [hfilter w, sum_filter]
      by_cases h4 : (X w ∩ Sx).card = 4
      · rw [if_pos h4]
        refine sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 ∈ X w ∧ p.2 ∈ X w
        · rw [if_pos hp]
          refine sum_congr rfl fun j _ => ?_
          rw [if_pos (show (X w ∩ Sx).card = 4 ∧ p.1 ∈ X w ∧ p.2 ∈ X w from ⟨h4, hp⟩)]
        · rw [if_neg hp]
          symm
          exact sum_eq_zero fun j _ => by rw [if_neg (fun h => hp h.2), mul_zero]
      · rw [if_neg h4]
        symm
        exact sum_eq_zero fun p _ => sum_eq_zero fun j _ => by
          rw [if_neg (fun h => h4 h.1), mul_zero]
    have hR : q.avg (fun w => if (X w ∩ Sx).card = 4 then
        ((Single.ordered (X w ∩ C i).card : ℕ) : ℝ) / 2 else 0) =
        ∑ p ∈ (C i).offDiag, pairZ q X Sx p.1 p.2 / 2 := by
      have hpt : ∀ w, (if (X w ∩ Sx).card = 4 then
          ((Single.ordered (X w ∩ C i).card : ℕ) : ℝ) / 2 else 0) =
          (1/2) * ∑ p ∈ (C i).offDiag,
            (if (X w ∩ Sx).card = 4 ∧ p.1 ∈ X w ∧ p.2 ∈ X w then (1:ℝ) else 0) := by
        intro w
        by_cases h4 : (X w ∩ Sx).card = 4
        · rw [if_pos h4, Single.ordered, Nat.mul_sub_one, ← offDiag_card, hfilter w,
            card_filter]
          push_cast
          rw [div_eq_inv_mul, one_div]
          congr 1
          refine sum_congr rfl fun p _ => ?_
          by_cases hp : p.1 ∈ X w ∧ p.2 ∈ X w
          · rw [if_pos hp, if_pos (show (X w ∩ Sx).card = 4 ∧ p.1 ∈ X w ∧ p.2 ∈ X w from ⟨h4, hp⟩)]
          · rw [if_neg hp, if_neg (fun h => hp h.2)]
        · rw [if_neg h4]
          symm
          refine mul_eq_zero_of_right _ (sum_eq_zero fun p _ => ?_)
          rw [if_neg (fun h => h4 h.1)]
      rw [show (fun w => if (X w ∩ Sx).card = 4 then
          ((Single.ordered (X w ∩ C i).card : ℕ) : ℝ) / 2 else 0) = fun w => (1/2) *
          ∑ p ∈ (C i).offDiag,
            (if (X w ∩ Sx).card = 4 ∧ p.1 ∈ X w ∧ p.2 ∈ X w then (1:ℝ) else 0) from
          funext hpt, q.avg_smul, q.avg_sum, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      unfold pairZ
      ring
    rw [hL, hR]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨he, hf, hef⟩ := mem_offDiag.mp hp
    -- the remaining labels: `∑_j pairM_j = 2 pairZ`
    have hmsum : ∑ j ∈ S, pairM q X Sx p.1 p.2 (C j) = 2 * pairZ q X Sx p.1 p.2 := by
      unfold pairM pairZ
      rw [← q.avg_sum, ← q.avg_smul]
      congr 1
      funext w
      split_ifs with h
      · obtain ⟨h4, h1, h2⟩ := h
        have hcount2 : ∑ j ∈ S, ((X w ∩ C j) \ {p.1, p.2}).card =
            ((X w ∩ Sx) \ {p.1, p.2}).card := by
          have e1 : (X w ∩ Sx) \ {p.1, p.2} = S.biUnion (fun j => (X w ∩ C j) \ {p.1, p.2}) := by
            rw [hcover, inter_biUnion]
            ext e
            simp only [mem_sdiff, mem_biUnion]
            constructor
            · rintro ⟨⟨j, hj, he'⟩, hne⟩; exact ⟨j, hj, he', hne⟩
            · rintro ⟨j, hj, he', hne⟩; exact ⟨⟨j, hj, he'⟩, hne⟩
          rw [e1, card_biUnion]
          intro k hk l hl' hkl
          exact Disjoint.mono (sdiff_subset.trans inter_subset_right)
            (sdiff_subset.trans inter_subset_right) (hdisj hk hl' hkl)
        have hmem : p ∈ (X w ∩ Sx).offDiag := mem_offDiag.mpr
          ⟨mem_inter.mpr ⟨h1, hC i hi he⟩, mem_inter.mpr ⟨h2, hC i hi hf⟩, hef⟩
        rw [← Nat.cast_sum, hcount2, offDiag_rest hmem, h4]
        norm_num
      · simp
    have hterm : ∀ j ∈ S, 1 / x j * pairT q X Sx p.1 p.2 (C j) ≤
        pairM q X Sx p.1 p.2 (C j) / 4 := by
      intro j hj
      have hT0 : 0 ≤ pairT q X Sx p.1 p.2 (C j) := avg_nonneg' q fun w => by
        split_ifs <;> norm_num
      have hTZ : pairT q X Sx p.1 p.2 (C j) ≤ pairZ q X Sx p.1 p.2 :=
        q.avg_mono fun w => by split_ifs <;> norm_num
      have hm0 : 0 ≤ pairM q X Sx p.1 p.2 (C j) := avg_nonneg' q fun w => by
        split
        · exact Nat.cast_nonneg _
        · exact le_rfl
      exact pair_term hπ0 (hν0 j) hT0 hTZ hm0 (hνπ j hj) (hP1 i hi p.1 he p.2 hf hef j hj)
        (hP2 i hi p.1 he p.2 hf hef j hj)
    calc ∑ j ∈ S, 1 / x j * pairT q X Sx p.1 p.2 (C j)
        ≤ ∑ j ∈ S, pairM q X Sx p.1 p.2 (C j) / 4 := sum_le_sum hterm
      _ = pairZ q X Sx p.1 p.2 / 2 := by rw [← sum_div, hmsum]; ring
  -- assemble
  have hE : q.avg (fun w => Single.fourError S (N w) M a (∑ k ∈ S, N w k)) =
      q.avg (fun w => if (X w ∩ Sx).card = 4 then
        (if (Single.singles S (N w)).card = 0 then (1:ℝ) else 0) else 0) -
      ∑ i ∈ S, Single.price4 M (a i) * q.avg (fun w => if (X w ∩ Sx).card = 4 then
        ((Single.ordered (X w ∩ C i).card : ℕ) : ℝ) else 0) := by
    simp_rw [← q.avg_smul]
    rw [← q.avg_sum, ← q.avg_sub]
    congr 1
    funext w
    unfold Single.fourError
    rw [hsum w]
    by_cases h4 : (X w ∩ Sx).card = 4
    · simp only [h4, ite_true]
      rw [sub_right_inj]
      exact sum_congr rfl fun i hi => by rw [hcount w i hi]
    · simp only [h4, ite_false, mul_zero, sum_const_zero, sub_zero]
  have hpayE : q.avg (fun w => if (X w ∩ Sx).card = 4 then pay w else 0) ≤
      ∑ i ∈ S, Single.price4 M (a i) * q.avg (fun w => if (X w ∩ Sx).card = 4 then
        ((Single.ordered (X w ∩ C i).card : ℕ) : ℝ) else 0) := by
    have e : q.avg (fun w => if (X w ∩ Sx).card = 4 then pay w else 0) =
        ∑ i ∈ S, 2 * ((D - u i) ^ 2 / (16 * D)) * q.avg (fun w => if (X w ∩ Sx).card = 4 then
          ∑ p ∈ (X w ∩ C i).offDiag, ∑ j ∈ S,
            (1 / x j) * (if ((X w ∩ C j) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0) else 0) := by
      simp_rw [← q.avg_smul]
      rw [← q.avg_sum]
      congr 1
      funext w
      by_cases h4 : (X w ∩ Sx).card = 4
      · simp only [h4, ite_true, pay]
      · simp only [h4, ite_false, mul_zero, sum_const_zero]
    rw [e]
    refine sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left (hchild i hi)
      (show 0 ≤ 2 * ((D - u i) ^ 2 / (16 * D)) by positivity)
    refine h.trans (le_of_eq ?_)
    rw [show Single.price4 M (a i) = (D - u i) ^ 2 / (16 * D) from rfl, ← q.avg_smul,
      ← q.avg_smul]
    congr 1
    funext w
    split_ifs <;> ring
  have hcovE := sum_le_sum fun w (_ : w ∈ (univ : Finset Ω)) => hcov w
  rw [hE]
  have : q.avg (fun w => if (X w ∩ Sx).card = 4 then
      (if (Single.singles S (N w)).card = 0 then (1:ℝ) else 0) else 0) ≤
      q.avg (fun w => if (X w ∩ Sx).card = 4 then pay w else 0) := hcovE
  linarith

end law

end Reservations.Exterior.Spectral
