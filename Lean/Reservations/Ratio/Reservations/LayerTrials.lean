import Reservations.LayerStable
import Reservations.SpectralLayers
import TSPGap.CountProjectionStable

/-!
# The child count on a layer of the designated count is a sum of independent trials

Draft lines 1209–1233: "Given `N = s` ... The child count is a sum in law of `s` independent
Bernoulli trials ... Identify all variables outside the sublist and extract the coefficient of
degree `rank A₀ − s`."

For a law of label sets `Y` with a real stable fixed-rank weight (`draws_stable`, `draws_rank`),
a designated set `Sx` and a child set `C ⊆ Sx`:

* `layer_mass`: the extracted weight `projectCount w Sxᶜ (r − s)` has the masses
  `P(|Y ∩ Sx| = s, |Y ∩ C| = k)`;
* `layer_trials`: there are `m ≤ s` trials `q_j ∈ [0,1]` and `π ≥ 0` with
  `E[1{|Y ∩ Sx| = s} t^{|Y ∩ C|}] = π ∏_j (1 − q_j + q_j t)` for all real `t`.

The three-exit layer (`s = 3`, padding to three trials, the `triple` input of
`Single.endpoint_hit`) is in `LayerTriple`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset TSPGap
open Reservations.Exterior.Trees Reservations.Exterior.Trees.Count
open scoped Classical

section
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

theorem layer_mass (q : Law Ω) (Y : Ω → Finset ι) {r : ℕ}
    (hrank : ∀ w, q.mass w ≠ 0 → (Y w).card = r) (Sx C : Finset ι) (hC : C ⊆ Sx) (s k : ℕ)
    (hs : s ≤ r) :
    weightMass (projectCount (pushW q Y) (univ \ Sx) (r - s)) (fun U => (U ∩ C).card = k) =
      q.avg (fun w => if (Y w ∩ Sx).card = s ∧ (Y w ∩ C).card = k then 1 else 0) := by
  rw [weightMass_projectCount, weightMass_pushW]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : q.mass w = 0
  · simp [hw]
  have hcard := hrank w hw
  have hsplit : (Y w ∩ Sx).card + (Y w ∩ (univ \ Sx)).card = r := by
    rw [← hcard, ← card_union_of_disjoint]
    · congr 1
      ext a; by_cases ha : a ∈ Sx <;> simp [ha]
    · rw [disjoint_left]
      intro a ha hb
      simp only [mem_inter, mem_sdiff] at ha hb
      exact hb.2.2 ha.2
  have h1 : (Y w ∩ (univ \ Sx)).card = r - s ↔ (Y w ∩ Sx).card = s := by omega
  have h2 : (Y w \ (univ \ Sx)) ∩ C = Y w ∩ C := by
    ext a
    by_cases ha : a ∈ C
    · simp [ha, hC ha]
    · simp [ha]
  simp only [h1, h2]

/-- **The child count on a layer is a sum of independent trials.** -/
theorem layer_trials (q : Law Ω) (Y : Ω → Finset ι) {r : ℕ}
    (hst : IsRealStable (genPoly (pushW q Y))) (hrank : ∀ w, q.mass w ≠ 0 → (Y w).card = r)
    (Sx C : Finset ι) (hC : C ⊆ Sx) (s : ℕ) (hs : s ≤ r) :
    ∃ (m : ℕ) (qv : Fin m → ℝ) (π : ℝ), m ≤ s ∧ 0 ≤ π ∧ (∀ j, qv j ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ t : ℝ, q.avg (fun w => if (Y w ∩ Sx).card = s then t ^ (Y w ∩ C).card else 0) =
        π * ∏ j, (1 - qv j + qv j * t) := by
  set w := pushW q Y with hwdef
  have hr : FixedRankWeight r w := fixedRank_pushW q Y hrank
  set w3 := projectCount w (univ \ Sx) (r - s) with hw3
  -- the layer mass
  set π := totalMass w3 with hπ
  have hπval : π = q.avg (fun w => if (Y w ∩ Sx).card = s then 1 else 0) := by
    have h := fun k => layer_mass q Y hrank Sx C hC s k hs
    rw [hπ, hw3, totalMass_projectCount, weightMass_pushW]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : q.mass v = 0
    · simp [hv]
    have hcard := hrank v hv
    have hsplit : (Y v ∩ Sx).card + (Y v ∩ (univ \ Sx)).card = r := by
      rw [← hcard, ← card_union_of_disjoint]
      · congr 1
        ext a; by_cases ha : a ∈ Sx <;> simp [ha]
      · rw [disjoint_left]
        intro a ha hb
        simp only [mem_inter, mem_sdiff] at ha hb
        exact hb.2.2 ha.2
    have h1 : (Y v ∩ (univ \ Sx)).card = r - s ↔ (Y v ∩ Sx).card = s := by omega
    simp only [h1]
  have hπ0 : 0 ≤ π := by
    rw [hπval]
    exact sum_nonneg fun v _ => mul_nonneg (q.nonneg v) (by dsimp only; split <;> norm_num)
  -- the generating function as a sum over the child count
  have hexp : ∀ t : ℝ, q.avg (fun v => if (Y v ∩ Sx).card = s then t ^ (Y v ∩ C).card else 0) =
      ∑ k ∈ range (Fintype.card ι + 1), t ^ k *
        q.avg (fun v => if (Y v ∩ Sx).card = s ∧ (Y v ∩ C).card = k then 1 else 0) := by
    intro t
    simp_rw [← q.avg_smul]
    rw [← q.avg_sum]
    congr 1
    funext v
    have hk : (Y v ∩ C).card ∈ range (Fintype.card ι + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
    rw [← sum_erase_add _ _ hk, sum_eq_zero]
    · by_cases hv : (Y v ∩ Sx).card = s <;> simp [hv]
    · intro k hk'
      have hne : (Y v ∩ C).card ≠ k := fun h => (mem_erase.mp hk').1 h.symm
      simp [hne]
  rcases hπ0.eq_or_lt with hz | hpos
  · -- an empty layer
    refine ⟨0, Fin.elim0, 0, Nat.zero_le _, le_rfl, fun j => Fin.elim0 j, fun t => ?_⟩
    rw [zero_mul, hexp]
    refine sum_eq_zero fun k _ => ?_
    have hle : q.avg (fun v => if (Y v ∩ Sx).card = s ∧ (Y v ∩ C).card = k then (1:ℝ) else 0) ≤
        q.avg (fun v => if (Y v ∩ Sx).card = s then 1 else 0) :=
      q.avg_mono fun v => by
        by_cases h1 : (Y v ∩ Sx).card = s <;> by_cases h2 : (Y v ∩ C).card = k <;> simp [h1, h2]
    have h0 : 0 ≤ q.avg (fun v => if (Y v ∩ Sx).card = s ∧ (Y v ∩ C).card = k then (1:ℝ) else 0) :=
      sum_nonneg fun v _ => mul_nonneg (q.nonneg v) (by dsimp only; split <;> norm_num)
    rw [← hπval, ← hz] at hle
    rw [le_antisymm hle h0, mul_zero]
  -- a nonempty layer: normalize and apply the Bernoulli rank law
  have hst3 : IsRealStable (genPoly w3) := by
    rcases isRealStableOrZero_projectCount hst.isRealStableOrZero hr (weightNonneg_pushW q Y)
      (univ \ Sx) (r - s) with h0 | h0
    · exfalso
      have he := congrArg (MvPolynomial.eval (fun _ => (1:ℝ))) h0
      rw [Reservations.Exterior.Spectral.eval_genPoly] at he
      simp only [prod_const_one, mul_one, map_zero] at he
      rw [← hw3] at he
      have : π = 0 := by rw [hπ, totalMass]; exact he
      exact absurd this hpos.ne'
    · exact h0
  set w3' : Finset ι → ℝ := fun U => π⁻¹ * w3 U with hw3'
  have hst' : IsRealStable (genPoly w3') := by
    rw [hw3', ← const_mul_genPoly]
    exact hst3.const_mul (inv_ne_zero hpos.ne')
  have hr3 : FixedRankWeight s w3' := by
    intro U hU
    have h1 : w3 U ≠ 0 := fun h => hU (by simp [hw3', h])
    have := fixedRankWeight_projectCount hr (univ \ Sx) (r - s) U h1
    rw [this]; omega
  have hnn : WeightNonneg w3' := fun U =>
    mul_nonneg (inv_nonneg.mpr hπ0) (weightNonneg_projectCount (weightNonneg_pushW q Y) _ _ U)
  have htot : totalMass w3' = 1 := by
    rw [totalMass, hw3', ← mul_sum, ← totalMass, ← hπ, inv_mul_cancel₀ hpos.ne']
  obtain ⟨m, qv, hqv, hlaw⟩ := exists_bernoulli_rank_law hst' hr3 hnn htot C
  have hlaw' : ∀ k, q.avg (fun v => if (Y v ∩ Sx).card = s ∧ (Y v ∩ C).card = k then 1 else 0) =
      π * Bernoulli.probCount qv k := by
    intro k
    rw [← hlaw k, ← layer_mass q Y hrank Sx C hC s k hs]
    unfold weightMass
    rw [mul_sum]
    refine sum_congr rfl fun U _ => ?_
    simp only [hw3']
    split <;> field_simp <;> first | rfl | ring
  -- at most `s` trials
  have hm : m ≤ s := by
    have htop : 0 < Bernoulli.probCount qv m := by
      have := Trials.positive_top qv (fun j => (hqv j).1)
      simpa using this
    rw [← hlaw m] at htop
    by_contra hms
    push Not at hms
    apply htop.ne'
    unfold weightMass
    refine sum_eq_zero fun U _ => ?_
    split
    · rename_i hU
      by_cases h0 : w3' U = 0
      · exact h0
      · exfalso
        have := hr3 U h0
        have hle := card_le_card (inter_subset_left : U ∩ C ⊆ U)
        omega
    · rfl
  refine ⟨m, qv, π, hm, hπ0, fun j => ⟨(hqv j).1.le, (hqv j).2⟩, fun t => ?_⟩
  rw [hexp]
  simp_rw [hlaw']
  have hgen : ∑ k ∈ range (Fintype.card ι + 1), t ^ k * (π * Bernoulli.probCount qv k) =
      π * ∑ k ∈ range (m + 1), Bernoulli.probCount qv k * t ^ k := by
    rw [mul_sum]
    have hmι : m + 1 ≤ Fintype.card ι + 1 := by
      have := card_le_univ (univ \ Sx)
      have hs' : s ≤ Fintype.card ι := by
        by_contra hc
        push Not at hc
        -- if the layer is nonempty, `s ≤ |ι|`
        obtain ⟨v, hv⟩ : ∃ v, q.mass v ≠ 0 ∧ (Y v ∩ Sx).card = s := by
          by_contra hcon
          push Not at hcon
          apply hpos.ne'
          rw [hπval]
          refine sum_eq_zero fun v _ => ?_
          by_cases hv : q.mass v = 0
          · simp [hv]
          · simp [hcon v hv]
        have := card_le_univ (Y v ∩ Sx)
        omega
      omega
    rw [← sum_range_add_sum_Ico _ hmι, sum_eq_zero (s := Ico (m+1) (Fintype.card ι + 1)), add_zero]
    · exact sum_congr rfl fun k _ => by ring
    · intro k hk
      rw [BinomialLaw.probCount_big qv (by simpa using (mem_Ico.mp hk).1), mul_zero, mul_zero]
  rw [hgen]
  congr 1
  have hq01 : ∀ j, qv j ∈ Set.Icc (0:ℝ) 1 := fun j => ⟨(hqv j).1.le, (hqv j).2⟩
  have h1 : ∑ k ∈ range (m + 1), Bernoulli.probCount qv k * t ^ k =
      (trialLaw qv hq01).avg (fun T => ∏ _i ∈ T, t) := by
    have he := BinomialLaw.expect_eq_count (fun k => t ^ k) qv
    rw [Fintype.card_fin] at he
    rw [show ∑ k ∈ range (m + 1), Bernoulli.probCount qv k * t ^ k =
      ∑ n ∈ range (m + 1), t ^ n * Bernoulli.probCount qv n from
        sum_congr rfl fun k _ => mul_comm _ _, ← he, Bernoulli.expect_def]
    unfold Law.avg trialLaw
    simp only [prod_const]
    exact sum_congr rfl fun T _ => mul_comm _ _
  rw [h1, trial_prod]
  exact prod_congr rfl fun j _ => by ring

end

end Reservations.Exterior.Spectral
