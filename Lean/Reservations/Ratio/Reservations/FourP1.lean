import Reservations.FourTwo

/-!
# The two-trial law on the four-exit layer of `draws` (the (P1) half of `Stage.PairLaws`)

Draft lines 1212–1233 and 1283–1286: "Given this pair and `N = 4`, the remaining means
`ν'_j ≤ ν_j` give expected payment at most `A_i^* ∑_j (ν'_j)²/(2ν_j)` by the two-trial law".

* `two_trials_newton`: for at most two independent trials, `4 P(N = 2) ≤ (P(N = 1) + 2 P(N = 2))²`
  (`4xy ≤ (x + y)²`);
* `cyl_two`: for a rank-four nonnegative weight that is stable or zero and a pair `e ≠ f`, the
  count of the cylinder `e, f ∈ U` along `F ∌ e, f` satisfies `4 T Z ≤ M²` (TSPGap
  `exists_bernoulli_rank_law_cylinder`; the count is at most two, so at most two trials);
* `pairP1`, `pairP1_draws`: (P1) `4 pairT · pairZ ≤ pairM²` for a real stable fixed-rank label
  law, and for `draws` (layer weight via `layer_sum`);
* `Stage.pairTwo_proved`, `Schedules.pairTwoAll_proved`;
* `Assembly.exteriorOpen_of_cert_only`, `Assembly.exteriorOpen_of_testBin_only`: `ExteriorOpen`
  from a max-entropy limit with `TestCertAll` (resp. `TestBinAll`) alone.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset TSPGap
open Reservations.Exterior.Trees Reservations.Exterior.Trees.Count
open scoped Classical

/-- **Two trials**: `4 P(N = 2) ≤ (P(N = 1) + 2 P(N = 2))²` for at most two independent trials. -/
theorem two_trials_newton {m : ℕ} (qv : Fin m → ℝ) (hm : m ≤ 2) :
    4 * Bernoulli.probCount qv 2 ≤
      (Bernoulli.probCount qv 1 + 2 * Bernoulli.probCount qv 2) ^ 2 := by
  interval_cases m
  · rw [BinomialLaw.probCount_big qv (by simp)]
    simp only [mul_zero, add_zero]
    positivity
  · rw [BinomialLaw.probCount_big qv (by simp)]
    simp only [mul_zero, add_zero]
    positivity
  · have hset : (univ : Finset (Fin 2)).powersetCard 2 = {univ} := by
      ext S
      simp only [mem_powersetCard, mem_singleton]
      exact ⟨fun hs => eq_of_subset_of_card_le hs.1 (by rw [hs.2, card_univ, Fintype.card_fin]),
        fun hs => by simp [hs]⟩
    have h2 : Bernoulli.probCount qv 2 = qv 0 * qv 1 := by
      rw [Bernoulli.probCount_def, hset, sum_singleton, Bernoulli.atomProb]
      simp [Fin.prod_univ_two]
    have he0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have h1 : Bernoulli.probCount qv 1 = qv 0 * (1 - qv 1) + qv 1 * (1 - qv 0) := by
      have hone : Bernoulli.probCount qv 1 =
          ∑ i, qv i * ∏ k ∈ (univ : Finset (Fin 2)).erase i, (1 - qv k) := by
        rw [Bernoulli.probCount_def, powersetCard_one, sum_map]
        refine sum_congr rfl fun i _ => ?_
        simp only [Function.Embedding.coeFn_mk]
        unfold Bernoulli.atomProb
        rw [prod_singleton, sdiff_singleton_eq_erase]
      rw [hone, Fin.sum_univ_two, he0, he1, prod_singleton, prod_singleton]
    rw [h1, h2]
    nlinarith [sq_nonneg (qv 0 - qv 1)]

section weights
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cyl_iff (U : Finset ι) (e f : ι) :
    cylinderEvent ({e, f} : Finset ι) ∅ U ↔ (e ∈ U ∧ f ∈ U) := by
  unfold cylinderEvent
  simp [insert_subset_iff]

/-- **The two-trial law of a cylinder of a rank-four stable weight.** -/
theorem cyl_two {w : Finset ι → ℝ} (hst : IsRealStableOrZero (genPoly w))
    (hr : FixedRankWeight 4 w) (hnn : WeightNonneg w) {e f : ι} (hef : e ≠ f)
    (F : Finset ι) (heF : e ∉ F) (hfF : f ∉ F) :
    4 * (∑ U, w U * (if e ∈ U ∧ f ∈ U then (if (U ∩ F).card = 2 then (1:ℝ) else 0) else 0)) *
        (∑ U, w U * (if e ∈ U ∧ f ∈ U then (1:ℝ) else 0)) ≤
      (∑ U, w U * (if e ∈ U ∧ f ∈ U then ((U ∩ F).card : ℝ) else 0)) ^ 2 := by
  set cyl := cylinderFaceWeight w ({e, f} : Finset ι) ∅ with hcyl
  have hcylv : ∀ U, cyl U = w U * (if e ∈ U ∧ f ∈ U then (1:ℝ) else 0) := by
    intro U
    rw [hcyl, cylinderFaceWeight]
    by_cases h : e ∈ U ∧ f ∈ U
    · rw [if_pos ((cyl_iff U e f).mpr h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h ((cyl_iff U e f).mp h')), if_neg h, mul_zero]
  have hZ : ∑ U, w U * (if e ∈ U ∧ f ∈ U then (1:ℝ) else 0) = totalMass cyl := by
    rw [totalMass]
    exact sum_congr rfl fun U _ => (hcylv U).symm
  -- the support: four labels, two of them `e, f`, so at most two in `F`
  have hsupp : ∀ U, w U ≠ 0 → e ∈ U → f ∈ U → (U ∩ F).card ≤ 2 := by
    intro U hU heU hfU
    have h4 := hr U hU
    have hsub : U ∩ F ⊆ U \ {e, f} := by
      intro a ha
      rw [mem_inter] at ha
      rw [mem_sdiff, mem_insert, mem_singleton]
      refine ⟨ha.1, fun h => ?_⟩
      rcases h with rfl | rfl
      · exact heF ha.2
      · exact hfF ha.2
    have hpair : ({e, f} : Finset ι) ⊆ U := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha'
      · exact heU
      · rw [mem_singleton.mp ha']; exact hfU
    have := card_le_card hsub
    rw [card_sdiff_of_subset hpair, card_pair hef, h4] at this
    exact this
  have hZ0 : 0 ≤ totalMass cyl := by
    rw [← hZ]
    exact sum_nonneg fun U _ => mul_nonneg (hnn U) (by split <;> norm_num)
  rcases hZ0.eq_or_lt with hZz | hZpos
  · rw [hZ, ← hZz, mul_zero]
    positivity
  -- a positive cylinder: the weight is stable
  have hst' : IsRealStable (genPoly w) := by
    rcases hst with h0 | h
    · exfalso
      have he := congrArg (MvPolynomial.eval (fun _ => (1:ℝ))) h0
      rw [eval_genPoly] at he
      simp only [prod_const_one, mul_one, map_zero] at he
      have hle : totalMass cyl ≤ ∑ S, w S := by
        rw [totalMass]
        exact sum_le_sum fun U _ => by
          rw [hcylv U]
          split_ifs
          · rw [mul_one]
          · rw [mul_zero]; exact hnn U
      linarith
    · exact h
  obtain ⟨m, qv, hqv, hlaw⟩ := exists_bernoulli_rank_law_cylinder hst' hr hnn
    (disjoint_empty_right _) (by rw [card_pair hef]; norm_num) hZpos F
  -- the normalized masses
  have hmass : ∀ k, (∑ U, w U * (if e ∈ U ∧ f ∈ U then
      (if (U ∩ F).card = k then (1:ℝ) else 0) else 0)) =
      totalMass cyl * Bernoulli.probCount qv k := by
    intro k
    rw [← hlaw k, weightMass, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    rw [← hcyl, hcylv U]
    have hne : totalMass cyl ≠ 0 := hZpos.ne'
    by_cases h : e ∈ U ∧ f ∈ U <;> by_cases hk : (U ∩ F).card = k <;>
      simp [h, hk, hne] <;> field_simp
  -- at most two trials
  have hm : m ≤ 2 := by
    by_contra hm2
    push Not at hm2
    have htop : 0 < Bernoulli.probCount qv m := by
      have := Trials.positive_top qv (fun j => (hqv j).1)
      simpa using this
    have hzero : (∑ U, w U * (if e ∈ U ∧ f ∈ U then
        (if (U ∩ F).card = m then (1:ℝ) else 0) else 0)) = 0 := by
      refine sum_eq_zero fun U _ => ?_
      by_cases hU : w U = 0
      · rw [hU, zero_mul]
      · by_cases h : e ∈ U ∧ f ∈ U
        · have := hsupp U hU h.1 h.2
          rw [if_pos h, if_neg (by omega), mul_zero]
        · rw [if_neg h, mul_zero]
    rw [hmass m] at hzero
    have := mul_pos hZpos htop
    linarith
  -- the mean of the count is `P(1) + 2 P(2)` on the support
  have hM : (∑ U, w U * (if e ∈ U ∧ f ∈ U then ((U ∩ F).card : ℝ) else 0)) =
      (∑ U, w U * (if e ∈ U ∧ f ∈ U then (if (U ∩ F).card = 1 then (1:ℝ) else 0) else 0)) +
      2 * (∑ U, w U * (if e ∈ U ∧ f ∈ U then
        (if (U ∩ F).card = 2 then (1:ℝ) else 0) else 0)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    by_cases hU : w U = 0
    · rw [hU]; ring
    · by_cases h : e ∈ U ∧ f ∈ U
      · have hle := hsupp U hU h.1 h.2
        rw [if_pos h, if_pos h, if_pos h]
        rcases (show (U ∩ F).card = 0 ∨ (U ∩ F).card = 1 ∨ (U ∩ F).card = 2 by omega)
          with h0 | h1 | h2
        · rw [h0]; norm_num
        · rw [h1]; norm_num
        · rw [h2]; norm_num; ring
      · rw [if_neg h, if_neg h, if_neg h]; ring
  rw [hM, hmass 1, hmass 2, hZ]
  have hN := two_trials_newton qv hm
  have hZ2 : 0 ≤ totalMass cyl ^ 2 := sq_nonneg _
  have key := mul_le_mul_of_nonneg_left hN hZ2
  nlinarith [key]

end weights

section stable
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- **(P1)**: `4 pairT · pairZ ≤ pairM²` for designated exits `e ≠ f` and any `C ⊆ Sx`, for a
label law with a real stable fixed-rank weight. -/
theorem pairP1 (q : Law Ω) (Y : Ω → Finset ι) {r : ℕ} (hst : IsRealStable (genPoly (pushW q Y)))
    (hrank : ∀ w, (Y w).card = r) (Sx C : Finset ι) (hC : C ⊆ Sx)
    {e f : ι} (he : e ∈ Sx) (hf : f ∈ Sx) (hef : e ≠ f) :
    4 * pairT q Y Sx e f C * pairZ q Y Sx e f ≤ pairM q Y Sx e f C ^ 2 := by
  by_cases hr : 4 ≤ r
  swap
  · have h0 : ∀ w, (Y w ∩ Sx).card ≠ 4 := by
      intro w h
      have := card_le_card (inter_subset_left : Y w ∩ Sx ⊆ Y w)
      rw [hrank w] at this
      omega
    have hT0 : pairT q Y Sx e f C = 0 :=
      sum_eq_zero fun w _ => by
        show q.mass w * (if _ then _ else _) = 0
        rw [if_neg (fun h => h0 w h.1), mul_zero]
    rw [hT0, mul_zero, zero_mul]
    positivity
  have hnn : WeightNonneg (projectCount (pushW q Y) (univ \ Sx) (r - 4)) :=
    weightNonneg_projectCount (weightNonneg_pushW q Y) _ _
  have hst4 : IsRealStableOrZero (genPoly (projectCount (pushW q Y) (univ \ Sx) (r - 4))) :=
    isRealStableOrZero_projectCount hst.isRealStableOrZero
      (fixedRank_pushW q Y fun w _ => hrank w) (weightNonneg_pushW q Y) _ _
  have hr4 : FixedRankWeight 4 (projectCount (pushW q Y) (univ \ Sx) (r - 4)) := by
    have h := fixedRankWeight_projectCount (fixedRank_pushW q Y fun w _ => hrank w)
      (univ \ Sx) (r - 4)
    rwa [show r - (r - 4) = 4 by omega] at h
  have hls := fun G => layer_sum q Y hrank Sx hr G
  have hset : ∀ U : Finset ι, (U ∩ C) \ {e, f} = U ∩ (C \ {e, f}) := by
    intro U
    ext a
    simp only [mem_sdiff, mem_inter]
    tauto
  have hmemS : ∀ w, (e ∈ Y w ∩ Sx ∧ f ∈ Y w ∩ Sx) ↔ (e ∈ Y w ∧ f ∈ Y w) := by
    intro w
    simp only [mem_inter, he, hf, and_true]
  have hcS : ∀ w, Y w ∩ Sx ∩ C = Y w ∩ C := fun w => by
    rw [inter_assoc, inter_eq_right.mpr hC]
  have hZ : pairZ q Y Sx e f = ∑ U, projectCount (pushW q Y) (univ \ Sx) (r - 4) U *
      (if e ∈ U ∧ f ∈ U then (1:ℝ) else 0) := by
    rw [hls]
    unfold pairZ
    congr 1
    funext w
    by_cases h4 : (Y w ∩ Sx).card = 4
    · rw [if_pos h4]
      by_cases hU : e ∈ Y w ∧ f ∈ Y w
      · rw [if_pos ⟨h4, hU⟩, if_pos ((hmemS w).mpr hU)]
      · rw [if_neg (fun h => hU h.2), if_neg (fun h => hU ((hmemS w).mp h))]
    · rw [if_neg h4, if_neg (fun h => h4 h.1)]
  have hT : pairT q Y Sx e f C = ∑ U, projectCount (pushW q Y) (univ \ Sx) (r - 4) U *
      (if e ∈ U ∧ f ∈ U then (if (U ∩ (C \ {e, f})).card = 2 then (1:ℝ) else 0) else 0) := by
    rw [hls]
    unfold pairT
    congr 1
    funext w
    by_cases h4 : (Y w ∩ Sx).card = 4
    · rw [if_pos h4]
      by_cases hU : e ∈ Y w ∧ f ∈ Y w
      · rw [if_pos ⟨h4, hU⟩, if_pos ((hmemS w).mpr hU), ← hset, hcS]
      · rw [if_neg (fun h => hU h.2), if_neg (fun h => hU ((hmemS w).mp h))]
    · rw [if_neg h4, if_neg (fun h => h4 h.1)]
  have hM : pairM q Y Sx e f C = ∑ U, projectCount (pushW q Y) (univ \ Sx) (r - 4) U *
      (if e ∈ U ∧ f ∈ U then ((U ∩ (C \ {e, f})).card : ℝ) else 0) := by
    rw [hls]
    unfold pairM
    congr 1
    funext w
    by_cases h4 : (Y w ∩ Sx).card = 4
    · rw [if_pos h4]
      by_cases hU : e ∈ Y w ∧ f ∈ Y w
      · rw [if_pos ⟨h4, hU⟩, if_pos ((hmemS w).mpr hU), ← hset, hcS]
      · rw [if_neg (fun h => hU h.2), if_neg (fun h => hU ((hmemS w).mp h))]
    · rw [if_neg h4, if_neg (fun h => h4 h.1)]
  rw [hZ, hT, hM]
  exact cyl_two hst4 hr4 hnn hef (C \ {e, f}) (by simp) (by simp)

end stable

section draws
variable {n : ℕ} {x : Vec (n+1)}

/-- **(P1) for `draws`.** -/
theorem pairP1_draws (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P))
    (Sx C : Finset ((Edge n ⊕ RootLabel n) ⊕ RootLabel n)) (hC : C ⊆ Sx)
    {e f : (Edge n ⊕ RootLabel n) ⊕ RootLabel n} (he : e ∈ Sx) (hf : f ∈ Sx) (hef : e ≠ f) :
    4 * pairT (Conditioned.draws P hx ν hp) drawSet Sx e f C *
        pairZ (Conditioned.draws P hx ν hp) drawSet Sx e f ≤
      pairM (Conditioned.draws P hx ν hp) drawSet Sx e f C ^ 2 :=
  pairP1 _ drawSet (draws_stable P hx ν hν hP hp) draws_card Sx C hC he hf hef

end draws

end Reservations.Exterior.Spectral

namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical Matrix

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- **The two-trial law of `draws` holds** at every region. -/
theorem pairTwo_proved {P : Shore n} (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) : PairTwo L hx ν P hp := by
  intro S hS i hi e he f hf hef j hj
  have hCi : Spectral.countSet (outer (castShore P) i) ⊆ designated (castShore P) S :=
    subset_biUnion_of_mem (fun U => Spectral.countSet (outer (castShore P) U)) hi
  have hCj : Spectral.countSet (outer (castShore P) j) ⊆ designated (castShore P) S :=
    subset_biUnion_of_mem (fun U => Spectral.countSet (outer (castShore P) U)) hj
  exact Spectral.pairP1_draws P hx ν hν hP hp (designated (castShore P) S)
    (Spectral.countSet (outer (castShore P) j)) hCj (hCi he) (hCi hf) hef

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

theorem pairTwoAll_proved (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) :
    H.PairTwoAll ν := by
  intro R hR _ hp
  obtain ⟨_, hne, _, _⟩ := scheduled_P R hR
  exact Stage.pairTwo_proved H.regionList hx ν hν hne hp

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **The exterior ledger from the certificate alone** at a max-entropy limit: htri, hfour, the
parameters and the distinguished trials are all proved. -/
theorem exteriorOpen_of_cert_only (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧ L.TestCertAll ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, ht⟩ := h
  exact exteriorOpen_of_two_cert hn hc unit ⟨ν, hν, L.pairTwoAll_proved ν hν, ht⟩

/-- **The exterior ledger from the binomial test alone** at a max-entropy limit. -/
theorem exteriorOpen_of_testBin_only (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧ L.TestBinAll ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, ht⟩ := h
  exact exteriorOpen_of_testBin hn hc unit ⟨ν, hν,
    L.fourLayerAll_of_pairLaws ν hν (L.pairLawsAll_of_two ν hν (L.pairTwoAll_proved ν hν)), ht⟩

end Reservations.Assembly
