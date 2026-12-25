import Reservations.FourBounds

/-!
# The four-exit covering at one outcome (Draft lines 1280–1289)

"Give each present unordered pair in `i` weight `A_i^* = (D − u_i)²/(8D)`. Pay `2A_i^*/ν_j` if
both remaining labels lie in child `j`. ... Two pairs in different children receive at least
`(2D − u_i − u_j)²/[4D(D − u_i − u_j)] ≥ 1` in total by Cauchy–Schwarz. Four in one receive
`12A_i^*/ν_i ≥ 1`."

`cover_point`: at one outcome with four designated exits and no singleton child, the payment
`∑_i 2 price4_i ∑_{(e,f) ordered pair in child i} ∑_j [both remaining labels in child j]/x_j`
(`price4_i = (D − u_i)²/(16D) = A_i^*/2` per ordered pair) is at least one, for normalized
conditional means `x` with `x_i ≤ D − u_i`, `x_i + x_j ≤ D − u_i − u_j` and `x_i > 0` at every
child present (`Single.four_same`, `Single.double_pairs`).
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset

section cover
variable {E I : Type} [DecidableEq E] [DecidableEq I]

theorem offDiag_rest {A : Finset E} {p : E × E} (hp : p ∈ A.offDiag) :
    (A \ {p.1, p.2}).card = A.card - 2 := by
  obtain ⟨h1, h2, h12⟩ := mem_offDiag.mp hp
  have hsub : ({p.1, p.2} : Finset E) ⊆ A := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact h1
    · rw [mem_singleton.mp he]; exact h2
  rw [card_sdiff_of_subset hsub, card_pair h12]

/-- **The four-exit covering at one outcome.** -/
theorem cover_point (S : Finset I) (C : I → Finset E) (hdisj : (S : Set I).PairwiseDisjoint C)
    (Y : Finset E) (hY : ∑ k ∈ S, (Y ∩ C k).card = 4)
    (hns : ∀ k ∈ S, (Y ∩ C k).card ≠ 1)
    (D : ℝ) (u x : I → ℝ) (hD : 0 < D) (hu3 : ∀ i ∈ S, 3 * u i ≤ D)
    (hx0 : ∀ i ∈ S, 0 ≤ x i) (hxp : ∀ i ∈ S, 0 < (Y ∩ C i).card → 0 < x i)
    (h1 : ∀ i ∈ S, x i ≤ D - u i) (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i + x j ≤ D - u i - u j) :
    1 ≤ ∑ i ∈ S, 2 * ((D - u i) ^ 2 / (16 * D)) * ∑ p ∈ (Y ∩ C i).offDiag, ∑ j ∈ S,
      (1 / x j) * (if ((Y ∩ C j) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0) := by
  -- every term is nonnegative
  have hterm : ∀ i ∈ S, ∀ p : E × E, ∀ j ∈ S,
      0 ≤ (1 / x j) * (if ((Y ∩ C j) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0) := by
    intro i _ p j hj
    exact mul_nonneg (one_div_nonneg.mpr (hx0 j hj)) (by split <;> norm_num)
  have hinner : ∀ i ∈ S, ∀ p : E × E, 0 ≤ ∑ j ∈ S,
      (1 / x j) * (if ((Y ∩ C j) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0) :=
    fun i hi p => sum_nonneg fun j hj => hterm i hi p j hj
  have hT : ∀ i ∈ S, 0 ≤ 2 * ((D - u i) ^ 2 / (16 * D)) * ∑ p ∈ (Y ∩ C i).offDiag, ∑ j ∈ S,
      (1 / x j) * (if ((Y ∩ C j) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0) :=
    fun i hi => mul_nonneg (by positivity) (sum_nonneg fun p _ => hinner i hi p)
  -- a child with at least two exits
  obtain ⟨i, hi, hNi⟩ : ∃ i ∈ S, (Y ∩ C i).card ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [sum_eq_zero hcon] at hY
    exact absurd hY (by norm_num)
  have hle : ∀ k ∈ S, (Y ∩ C k).card ≤ 4 := fun k hk => by
    rw [← hY]; exact single_le_sum (f := fun k => (Y ∩ C k).card) (fun _ _ => Nat.zero_le _) hk
  have hrest : ∑ k ∈ S.erase i, (Y ∩ C k).card = 4 - (Y ∩ C i).card := by
    rw [← hY, ← add_sum_erase S _ hi]
    omega
  -- the payment of child `i` for the remaining labels in child `j`
  have hpay : ∀ j ∈ S, (∀ p ∈ (Y ∩ C i).offDiag, ((Y ∩ C j) \ {p.1, p.2}).card = 2) →
      ((Y ∩ C i).card * (Y ∩ C i).card - (Y ∩ C i).card : ℕ) * (1 / x j) ≤
        ∑ p ∈ (Y ∩ C i).offDiag, ∑ j ∈ S,
          (1 / x j) * (if ((Y ∩ C j) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0) := by
    intro j hj hall
    rw [← offDiag_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have := single_le_sum (fun j' hj' => hterm i hi p j' hj') hj
    rw [if_pos (hall p hp), mul_one] at this
    exact this
  rcases (show (Y ∩ C i).card = 2 ∨ (Y ∩ C i).card = 3 ∨ (Y ∩ C i).card = 4 by
    have := hns i hi; have := hle i hi; omega) with h2i | h3i | h4i
  · -- two pairs in different children
    obtain ⟨j, hj, hNj⟩ : ∃ j ∈ S.erase i, (Y ∩ C j).card ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [sum_eq_zero hcon] at hrest
      omega
    have hjS := mem_of_mem_erase hj
    have hji := ne_of_mem_erase hj
    have h2j : (Y ∩ C j).card = 2 := by
      have := single_le_sum (fun _ _ => Nat.zero_le _) hj (f := fun k => (Y ∩ C k).card)
      have := hns j hjS
      omega
    have hdij : Disjoint (C i) (C j) := hdisj hi hjS (Ne.symm hji)
    have hxi := hxp i hi (by omega)
    have hxj := hxp j hjS (by omega)
    -- remaining labels of a pair in `i` are the two in `j`, and conversely
    have hallij : ∀ p ∈ (Y ∩ C i).offDiag, ((Y ∩ C j) \ {p.1, p.2}).card = 2 := by
      intro p hp
      obtain ⟨hp1, hp2, -⟩ := mem_offDiag.mp hp
      have : (Y ∩ C j) \ {p.1, p.2} = Y ∩ C j := by
        refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun e he hep => ?_)
        rcases mem_insert.mp hep with rfl | hep'
        · exact disjoint_left.mp hdij (mem_inter.mp hp1).2 (mem_inter.mp he).2
        · rw [mem_singleton.mp hep'] at he
          exact disjoint_left.mp hdij (mem_inter.mp hp2).2 (mem_inter.mp he).2
      rw [this, h2j]
    have hallji : ∀ p ∈ (Y ∩ C j).offDiag, ((Y ∩ C i) \ {p.1, p.2}).card = 2 := by
      intro p hp
      obtain ⟨hp1, hp2, -⟩ := mem_offDiag.mp hp
      have : (Y ∩ C i) \ {p.1, p.2} = Y ∩ C i := by
        refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun e he hep => ?_)
        rcases mem_insert.mp hep with rfl | hep'
        · exact disjoint_left.mp hdij (mem_inter.mp he).2 (mem_inter.mp hp1).2
        · rw [mem_singleton.mp hep'] at he
          exact disjoint_left.mp hdij (mem_inter.mp he).2 (mem_inter.mp hp2).2
      rw [this, h2i]
    have hc2 : ((2 * 2 - 2 : ℕ) : ℝ) = 2 := by norm_num
    have hpi := hpay j hjS hallij
    rw [h2i, hc2] at hpi
    -- the same bound for child `j`
    have hpj : ((Y ∩ C j).card * (Y ∩ C j).card - (Y ∩ C j).card : ℕ) * (1 / x i) ≤
        ∑ p ∈ (Y ∩ C j).offDiag, ∑ k ∈ S,
          (1 / x k) * (if ((Y ∩ C k) \ {p.1, p.2}).card = 2 then (1:ℝ) else 0) := by
      rw [← offDiag_card, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => ?_
      have := single_le_sum (fun j' hj' => hterm j hjS p j' hj') hi
      rw [if_pos (hallji p hp), mul_one] at this
      exact this
    rw [h2j, hc2] at hpj
    have hsub : ({i, j} : Finset I) ⊆ S := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk'
      · exact hi
      · rw [mem_singleton.mp hk']; exact hjS
    have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hT k hk)
    rw [sum_pair (Ne.symm hji)] at hsum
    have hcs := Single.double_pairs hD hxi hxj (h2 i hi j hjS (Ne.symm hji))
    have hpi' := mul_le_mul_of_nonneg_left hpi
      (show 0 ≤ 2 * ((D - u i) ^ 2 / (16 * D)) by positivity)
    have hpj' := mul_le_mul_of_nonneg_left hpj
      (show 0 ≤ 2 * ((D - u j) ^ 2 / (16 * D)) by positivity)
    have e1 : 2 * ((D - u i) ^ 2 / (16 * D)) * (2 * (1 / x j)) = (D - u i) ^ 2 / (4 * D * x j) := by
      field_simp; ring
    have e2 : 2 * ((D - u j) ^ 2 / (16 * D)) * (2 * (1 / x i)) = (D - u j) ^ 2 / (4 * D * x i) := by
      field_simp; ring
    linarith
  · -- three in one child leave a singleton
    exfalso
    obtain ⟨j, hj, hNj⟩ : ∃ j ∈ S.erase i, (Y ∩ C j).card ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [sum_eq_zero hcon] at hrest
      omega
    have := single_le_sum (fun _ _ => Nat.zero_le _) hj (f := fun k => (Y ∩ C k).card)
    have := hns j (mem_of_mem_erase hj)
    omega
  · -- four in one child
    have hxi := hxp i hi (by omega)
    have hallii : ∀ p ∈ (Y ∩ C i).offDiag, ((Y ∩ C i) \ {p.1, p.2}).card = 2 := by
      intro p hp
      rw [offDiag_rest hp, h4i]
    have hc12 : ((4 * 4 - 4 : ℕ) : ℝ) = 12 := by norm_num
    have hpi := hpay i hi hallii
    rw [h4i, hc12] at hpi
    have hsum := single_le_sum (fun k hk => hT k hk) hi
    have hfs := Single.four_same hD hxi (h1 i hi) (hu3 i hi)
    have hpi' := mul_le_mul_of_nonneg_left hpi
      (show 0 ≤ 2 * ((D - u i) ^ 2 / (16 * D)) by positivity)
    have e1 : 2 * ((D - u i) ^ 2 / (16 * D)) * (12 * (1 / x i)) = 12 * ((D - u i) ^ 2 / (8 * D)) / x i := by
      field_simp; ring
    linarith

end cover

end Reservations.Exterior.Spectral
