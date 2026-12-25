import Reservations.LayerTriple
import Reservations.DetWiringPSD
import Reservations.DetExits
import Reservations.RestLaw

/-!
# The dense test from the four-exit layer and the eight-coordinate test alone

Everything in `Stage.TrialInputs` except the four-exit layer and the eight-coordinate test is
produced here from the determinantal law of `draws`:

* the trials: the eigenvalues `λ` of the designated block (`diag_of_contraction`), padded by three
  zero trials (`padQ`), so that three distinct distinguished trials always exist; the padding
  changes neither the law of the count nor the draft's `L`, `D` (`pad_avg`, `Lfun_pad`,
  `Dfun_pad`), weights `h` and amplitudes `A` are padded by zeros (`padW`, `padA`);
* `t₁`: a trial of largest mean, so `λ_{t₁} ≥ 1 + M − p` (`draws_top_nonempty`);
* `t₂, t₃`: the two largest weights among the other trials (`hmax`), numbered so that
  `q₂ ≥ q₃` (`exists_top_two_ordered`);
* the derivative formulas, the occupancy identity (`spectral_inputs`) and the three-exit layer
  (`htri_draws`).

What remains (`Stage.FourLayer`, `Stage.TestBin`):

* `FourLayer`: `E[fourError] ≤ 0` for every `a` with `0 ≤ a_i`, `μ_i ≤ a_i ≤ 1`;
* `TestBin`: per sublist and endpoint choice, parameters `a, b, R, c` (with `μ_i ≤ b_i`,
  `0 ≤ a_i`, `μ_i ≤ a_i ≤ 1` and the constraints of `endpoint_hit`) for which the
  eight-coordinate test holds at every shifted binomial rest law `k + Bin(m, y)` and all
  `0 ≤ q₃ ≤ q₂ ≤ q₁ = 1 − d` with `1 + M − p ≤ q₁` and `M = q₁ + q₂ + q₃ + k + m y`
  (the form produced by `Compose.htest_of_cert_ordered` from `CertAt`).

`Stage.trialInputs_of_testBin`, `Schedules.trialInputsAll_of_testBin`,
`Assembly.exteriorOpen_of_testBin`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset

section pad
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Trials padded by three zero trials. -/
def padQ (lam : J → ℝ) : J ⊕ Fin 3 → ℝ := Sum.elim lam (fun _ => 0)

/-- Weights padded by zeros. -/
def padW {I : Type} (h : I → J → ℝ) (i : I) : J ⊕ Fin 3 → ℝ := Sum.elim (h i) (fun _ => 0)

/-- Amplitudes padded by zeros. -/
def padA {I : Type} (A : I → J → J → ℝ) (i : I) : J ⊕ Fin 3 → J ⊕ Fin 3 → ℝ :=
  Sum.elim (fun j => Sum.elim (A i j) (fun _ => 0)) (fun _ _ => 0)

theorem padQ_bounds {lam : J → ℝ} (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) :
    ∀ j, 0 ≤ padQ lam j ∧ padQ lam j ≤ 1 := by
  rintro (j | j)
  · exact hq j
  · exact ⟨le_rfl, zero_le_one⟩

theorem E_zero_insert {K : Type} [DecidableEq K] {q : K → ℝ} {a : K} {T : Finset K}
    (ha : a ∉ T) (h0 : q a = 0) (F : Finset K → ℝ) :
    Prefix.E q (insert a T) F = Prefix.E q T F := by
  rw [Prefix.E_insert ha, h0]
  ring

theorem E_map_inl (lam : J → ℝ) (T : Finset J) (F : Finset (J ⊕ Fin 3) → ℝ) :
    Prefix.E (padQ lam) (T.map Function.Embedding.inl) F =
      Prefix.E lam T (fun U => F (U.map Function.Embedding.inl)) := by
  induction T using Finset.induction_on generalizing F with
  | empty => simp [Prefix.E_empty]
  | insert a T ha ih =>
    rw [Finset.map_insert, Prefix.E_insert (by simpa using ha), Prefix.E_insert ha, ih, ih]
    simp only [padQ, Function.Embedding.inl_apply, Sum.elim_inl, Finset.map_insert]

/-- **Zero trials do not change the law**: averages over the padded trials are averages over
the original trials of the image. -/
theorem pad_avg (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1)
    (F : Finset (J ⊕ Fin 3) → ℝ) :
    (TrialMatrix.trialLaw (padQ lam) (padQ_bounds hq)).avg F =
      (TrialMatrix.trialLaw lam hq).avg (fun U => F (U.map Function.Embedding.inl)) := by
  rw [TrialMatrix.trial_avg, TrialMatrix.trial_avg]
  have hu : (univ : Finset (J ⊕ Fin 3)) = insert (Sum.inr 0) (insert (Sum.inr 1)
      (insert (Sum.inr 2) (univ.map Function.Embedding.inl))) := by
    ext x
    rcases x with j | k
    · simp
    · fin_cases k <;> simp
  rw [hu, E_zero_insert (by simp) (by simp [padQ]), E_zero_insert (by simp) (by simp [padQ]),
    E_zero_insert (by simp) (by simp [padQ]), E_map_inl]

theorem zeta_inl (U : Finset J) (j : J) :
    EightCoord.zeta (U.map Function.Embedding.inl : Finset (J ⊕ Fin 3)) (Sum.inl j) =
      EightCoord.zeta U j := by
  have hm : (Sum.inl j : J ⊕ Fin 3) ∈ U.map Function.Embedding.inl ↔ j ∈ U :=
    Finset.mem_map' Function.Embedding.inl
  unfold EightCoord.zeta
  by_cases hj : j ∈ U
  · rw [if_pos (hm.mpr hj), if_pos hj]
  · rw [if_neg (fun h => hj (hm.mp h)), if_neg hj]

theorem Lfun_pad (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) (r : ℝ) (j : J) :
    ChildMatrix.Lfun (TrialMatrix.trialLaw (padQ lam) (padQ_bounds hq)) id r (Sum.inl j) =
      ChildMatrix.Lfun (TrialMatrix.trialLaw lam hq) id r j := by
  unfold ChildMatrix.Lfun
  rw [pad_avg lam hq]
  refine congrArg _ (funext fun U => ?_)
  simp only [id, Finset.card_map, zeta_inl]

theorem Dfun_pad (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) (r R c M a : ℝ) (j k : J) :
    ChildMatrix.Dfun (TrialMatrix.trialLaw (padQ lam) (padQ_bounds hq)) id r R c M a
      (Sum.inl j) (Sum.inl k) =
      ChildMatrix.Dfun (TrialMatrix.trialLaw lam hq) id r R c M a j k := by
  unfold ChildMatrix.Dfun
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [if_pos (by simpa using hjk), if_pos hjk, pad_avg lam hq]
    refine congrArg _ (funext fun U => ?_)
    simp only [id, Finset.card_map, zeta_inl]

theorem first_pad {I : Type} (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) (h : I → J → ℝ)
    (i : I) (r : ℝ) :
    ∑ j, padW h i j * ChildMatrix.Lfun (TrialMatrix.trialLaw (padQ lam) (padQ_bounds hq)) id r j =
      ∑ j, h i j * ChildMatrix.Lfun (TrialMatrix.trialLaw lam hq) id r j := by
  rw [Fintype.sum_sum_type]
  have h0 : ∑ k : Fin 3, padW h i (Sum.inr k) *
      ChildMatrix.Lfun (TrialMatrix.trialLaw (padQ lam) (padQ_bounds hq)) id r (Sum.inr k) = 0 :=
    sum_eq_zero fun k _ => by simp [padW]
  rw [h0, add_zero]
  exact sum_congr rfl fun j _ => by rw [Lfun_pad lam hq]; rfl

theorem second_pad {I : Type} (lam : J → ℝ) (hq : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1) (h : I → J → ℝ)
    (A : I → J → J → ℝ) (i : I) (m r R c M a : ℝ) :
    ∑ j, ∑ k, (m ^ 2 * padW h i j * padW h i k - padA A i j k ^ 2) *
      ChildMatrix.Dfun (TrialMatrix.trialLaw (padQ lam) (padQ_bounds hq)) id r R c M a j k =
    ∑ j, ∑ k, (m ^ 2 * h i j * h i k - A i j k ^ 2) *
      ChildMatrix.Dfun (TrialMatrix.trialLaw lam hq) id r R c M a j k := by
  rw [Fintype.sum_sum_type]
  have h0 : ∑ j : Fin 3, ∑ k, (m ^ 2 * padW h i (Sum.inr j) * padW h i k -
      padA A i (Sum.inr j) k ^ 2) *
      ChildMatrix.Dfun (TrialMatrix.trialLaw (padQ lam) (padQ_bounds hq)) id r R c M a
        (Sum.inr j) k = 0 :=
    sum_eq_zero fun j _ => sum_eq_zero fun k _ => by simp [padW, padA]
  rw [h0, add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type]
  have h1 : ∑ k : Fin 3, (m ^ 2 * padW h i (Sum.inl j) * padW h i (Sum.inr k) -
      padA A i (Sum.inl j) (Sum.inr k) ^ 2) *
      ChildMatrix.Dfun (TrialMatrix.trialLaw (padQ lam) (padQ_bounds hq)) id r R c M a
        (Sum.inl j) (Sum.inr k) = 0 :=
    sum_eq_zero fun k _ => by simp [padW, padA]
  rw [h1, add_zero]
  exact sum_congr rfl fun k _ => by rw [Dfun_pad lam hq]; rfl

theorem occ_pad (lam : J → ℝ) : ∏ j, (1 - padQ lam j) = ∏ j, (1 - lam j) := by
  rw [Fintype.prod_sum_type]
  simp [padQ]

theorem sum_pad (lam : J → ℝ) : ∑ j, padQ lam j = ∑ j, lam j := by
  rw [Fintype.sum_sum_type]
  simp [padQ]

theorem wsum_pad {I : Type} (h : I → J → ℝ) (i : I) : ∑ j, padW h i j = ∑ j, h i j := by
  rw [Fintype.sum_sum_type]
  simp [padW]

theorem card_pad : 3 ≤ Fintype.card (J ⊕ Fin 3) := by
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

end pad

/-! ### The distinguished trials -/

section top
variable {K : Type} [Fintype K] [DecidableEq K]

theorem rest_swap (t1 u v : K) : TrialMatrix.rest t1 u v = TrialMatrix.rest t1 v u := by
  unfold TrialMatrix.rest
  rw [Finset.pair_comm u v]

/-- The two largest values of `f` off `t₁`. -/
theorem exists_top_two (f : K → ℝ) (t1 : K) (h3 : 3 ≤ Fintype.card K) :
    ∃ u v : K, u ≠ t1 ∧ v ≠ t1 ∧ u ≠ v ∧
      ∀ j ∈ TrialMatrix.rest t1 u v, f j ≤ f u ∧ f j ≤ f v := by
  have hA : (univ.erase t1).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ]
    omega
  obtain ⟨u, hu, hmax⟩ := exists_max_image (univ.erase t1) f hA
  have hB : ((univ.erase t1).erase u).Nonempty := by
    rw [← card_pos, card_erase_of_mem hu, card_erase_of_mem (mem_univ _), card_univ]
    omega
  obtain ⟨v, hv, hmax2⟩ := exists_max_image ((univ.erase t1).erase u) f hB
  refine ⟨u, v, (mem_erase.mp hu).1, (mem_erase.mp (mem_erase.mp hv).2).1,
    fun h => (mem_erase.mp hv).1 h.symm, fun j hj => ?_⟩
  simp only [TrialMatrix.rest, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
    not_or] at hj
  obtain ⟨j1, j2, j3⟩ := hj
  have hjA : j ∈ univ.erase t1 := mem_erase.mpr ⟨j1, mem_univ _⟩
  have hjB : j ∈ (univ.erase t1).erase u := mem_erase.mpr ⟨j2, hjA⟩
  exact ⟨hmax j hjA, hmax2 j hjB⟩

/-- The same, numbered so that `g t₂ ≥ g t₃`. -/
theorem exists_top_two_ordered (f g : K → ℝ) (t1 : K) (h3 : 3 ≤ Fintype.card K) :
    ∃ u v : K, (u ≠ t1 ∧ v ≠ t1 ∧ u ≠ v) ∧
      (∀ j ∈ TrialMatrix.rest t1 u v, f j ≤ f u ∧ f j ≤ f v) ∧ g v ≤ g u := by
  obtain ⟨u, v, h1, h2, h3, h4⟩ := exists_top_two f t1 h3
  by_cases hg : g v ≤ g u
  · exact ⟨u, v, ⟨h1, h2, h3⟩, h4, hg⟩
  · refine ⟨v, u, ⟨h2, h1, fun h => h3 h.symm⟩, fun j hj => ?_, (not_le.mp hg).le⟩
    rw [rest_swap] at hj
    exact (h4 j hj).symm

end top

end Reservations.Exterior.Spectral

namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical Matrix

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- **The four-exit layer**, for every admissible `a`. -/
def FourLayer (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
  ∀ S ⊆ L.children (castShore P), ∀ a : Shore (n+1) → ℝ,
    (∀ i ∈ S, 0 ≤ a i ∧ means (Conditioned.draws P hx ν hp) (castShore P) i ≤ a i ∧ a i ≤ 1) →
    (Conditioned.draws P hx ν hp).avg (fun w => Single.fourError S (exits (castShore P) w)
      (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) a
      (∑ i ∈ S, exits (castShore P) w i)) ≤ 0

/-- **The remaining eight-coordinate test**, at shifted binomial rest laws and ordered
`q₃ ≤ q₂ ≤ q₁ = 1 − d`, with `1 + M − p ≤ q₁` and `M = q₁ + q₂ + q₃ + k + m y`. -/
def TestBin (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
  ∀ S ⊆ L.children (castShore P),
    rangeCut (exitMean x ν P) < ∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i →
    ∀ r : Shore (n+1) → ℝ, (∀ i ∈ S, r i = 0 ∨ r i = breakAt s (excess x P) x (castShore P) i) →
    ∃ (a b : Shore (n+1) → ℝ) (R c : ℝ),
      (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ R) ∧ 0 ≤ R ∧ R ≤ 0.275 ∧ 0 ≤ c ∧ R ≤ 6*c ∧ R^2 ≤ 2*c ∧
      4*c ≤ 1 ∧
      (∀ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i ≤ b i) ∧
      (∀ i ∈ S, 0 ≤ a i ∧ means (Conditioned.draws P hx ν hp) (castShore P) i ≤ a i ∧ a i ≤ 1) ∧
      ∀ i ∈ S, ∀ (d q2 q3 : ℝ) (k m : ℕ) (y : ℝ), 0 ≤ d → d ≤ 1 → 0 ≤ q3 → q3 ≤ q2 →
        q2 ≤ 1 - d → 0 ≤ y → y ≤ 1 →
        1 + (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) - exitMean x ν P ≤
          1 - d →
        (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) =
          (1 - d) + q2 + q3 + (k + m * y) →
        ∀ z : Fin 8 → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j = 1 →
          0 ≤ BinomialLaw.test (exitMean x ν P)
            (Single.payment (firstPrice s (excess x P) x (castShore P) i)
              (kinkPrice s (excess x P) x (castShore P) i)
              (breakAt s (excess x P) x (castShore P) i) (r i))
            d q2 q3 (BinomialLaw.binLaw k m y) (b i) (r i) R c
            (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i) z

set_option maxHeartbeats 400000 in
/-- **`TrialInputs` from the four-exit layer and the remaining test.** -/
theorem trialInputs_of_testBin {s : Stage} {P : Shore n} (hν : IsMaxEntropyLimit ν)
    (hD : castShore P ∈ D) (hP : P.Nonempty) (he : excess x P < 2)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (hfour : FourLayer L hx ν P hp)
    (htest : TestBin L hx ν s P hp) : TrialInputs L hx ν s P hp := by
  intro S hS hM r hr
  -- the structural instance (not `Classical.propDecidable`) on the padded trial type
  letI : DecidableEq (designated (castShore P) S ⊕ Fin 3) := instDecidableEqSum
  obtain ⟨K, hK, hK1, hdet⟩ := Spectral.draws_det P hx ν hν hP hp
  have hcount : ∀ w, ∀ i ∈ S, exits (castShore P) w i =
      (Spectral.drawSet w ∩ Spectral.countSet (outer (castShore P) i)).card :=
    fun w i _ => Spectral.total_card _ w
  have hC : ∀ i ∈ S, Spectral.countSet (outer (castShore P) i) ⊆ designated (castShore P) S :=
    fun i hi => subset_biUnion_of_mem (fun U => Spectral.countSet (outer (castShore P) U)) hi
  have hdisj : (S : Set (Shore (n+1))).PairwiseDisjoint
      (fun U => Spectral.countSet (outer (castShore P) U)) := by
    intro i hi j hj hij
    exact countSet_disjoint (L.child_sub hD (hS hi))
      (L.siblings (castShore P) hD i (hS hi) j (hS hj) hij)
  have hcover : designated (castShore P) S =
      S.biUnion (fun U => Spectral.countSet (outer (castShore P) U)) := rfl
  have hsum : ∀ w, ∑ k ∈ S, exits (castShore P) w k =
      (Spectral.drawSet w ∩ designated (castShore P) S).card := by
    intro w
    rw [hcover, inter_biUnion, card_biUnion]
    · exact sum_congr rfl fun k hk => hcount w k hk
    · intro k hk l hl' hkl
      exact Disjoint.mono inter_subset_right inter_subset_right (hdisj hk hl' hkl)
  have hMavg : ∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i =
      (Conditioned.draws P hx ν hp).avg
        (fun w => ((Spectral.drawSet w ∩ designated (castShore P) S).card : ℝ)) := by
    unfold means
    rw [← (Conditioned.draws P hx ν hp).avg_sum S (fun i w => (exits (castShore P) w i : ℝ))]
    congr 1
    funext w
    rw [← hsum w, Nat.cast_sum]
  have hne : (designated (castShore P) S).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i = 0 := by
      intro i hi
      have hsub : Spectral.countSet (outer (castShore P) i) = ∅ := by
        rw [← subset_empty, ← hne]
        exact hC i hi
      unfold means
      refine sum_eq_zero fun w _ => ?_
      show (Conditioned.draws P hx ν hp).mass w * (exits (castShore P) w i : ℝ) = 0
      rw [hcount w i hi, hsub, inter_empty, card_empty, Nat.cast_zero, mul_zero]
    rw [sum_eq_zero hzero] at hM
    have hp2 := (p_bounds hx ν hν hP he).1
    have hr := (range_limit hp2 (p_bounds hx ν hν hP he).2).1
    linarith
  obtain ⟨V, lam, hl, hV, hKd⟩ := Spectral.diag_of_contraction hK hK1 (designated (castShore P) S)
  obtain ⟨hs, hw, hfirst, hsecond, hocc⟩ := Spectral.spectral_inputs S (exits (castShore P))
    Spectral.drawSet K hdet (designated (castShore P) S)
    (fun U => Spectral.countSet (outer (castShore P) U)) hC hdisj hcover hcount hne V lam hl hV hKd
  obtain ⟨a, b, R, c, hrR, hR0, hRu, hc0, h1, h2, h4, hmb, ha, htest'⟩ := htest S hS hM r hr
  have htri := Spectral.htri_draws P hx ν hν hP hp S (exits (castShore P)) K hdet
    (designated (castShore P) S) (fun U => Spectral.countSet (outer (castShore P) U)) hC hdisj
    hcover hcount V lam hl hV hKd a (fun i hi => (ha i hi).1) (fun i hi => (ha i hi).2.1)
  have hfour' := hfour S hS a ha
  -- the padded trials
  have hqt : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1 := fun j => hl j
  have hqt' := Spectral.padQ_bounds hqt
  have hMlam : ∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i =
      ∑ j, Spectral.padQ lam j := by
    rw [Spectral.sum_pad, hMavg, Spectral.mean_spectral hdet _ V lam hV hKd]
  -- `t₁`: a largest trial
  obtain ⟨t1, -, ht1⟩ := exists_max_image (univ : Finset (designated (castShore P) S ⊕ Fin 3))
    (Spectral.padQ lam) univ_nonempty
  have hq1 : 1 + (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) -
      exitMean x ν P ≤ Spectral.padQ lam t1 := by
    rw [hMavg]
    by_cases hpos : 0 < 1 + (Conditioned.draws P hx ν hp).avg
        (fun w => ((Spectral.drawSet w ∩ designated (castShore P) S).card : ℝ)) - exitMean x ν P
    · have hSc : designated (castShore P) S ⊆
          Spectral.countSet (cutEdges (P.image Fin.castSucc)) := by
        intro e he'
        obtain ⟨U, hU, heU⟩ := mem_biUnion.mp he'
        exact Spectral.countSet_mono (outer_in_cut (L.child_sub hD (hS hU))) heU
      obtain ⟨j, hj⟩ := Spectral.draws_top_nonempty P hP hx ν hp hdet hK hSc V lam hV hKd hpos
      exact hj.trans (ht1 (Sum.inl j) (mem_univ _))
    · have := (hqt' t1).1
      linarith
  -- `t₂, t₃`: the two largest weights off `t₁`, numbered so that `q₂ ≥ q₃`
  have htop := fun i => Spectral.exists_top_two_ordered
    (Spectral.padW (Spectral.wts (designated (castShore P) S)
      (fun U => Spectral.countSet (outer (castShore P) U)) V lam
      (means (Conditioned.draws P hx ν hp) (castShore P))) i) (Spectral.padQ lam) t1
    Spectral.card_pad
  choose t2 t3 hdist hmax hord using htop
  refine ⟨designated (castShore P) S ⊕ Fin 3, inferInstance, inferInstance, Spectral.padQ lam,
    hqt', t1, t2, t3, Spectral.padW (Spectral.wts (designated (castShore P) S)
      (fun U => Spectral.countSet (outer (castShore P) U)) V lam
      (means (Conditioned.draws P hx ν hp) (castShore P))),
    Spectral.padA (Spectral.amp (designated (castShore P) S)
      (fun U => Spectral.countSet (outer (castShore P) U)) V lam
      (means (Conditioned.draws P hx ν hp) (castShore P))), a, b, R, c, hrR, hR0, hRu, hc0, h1,
    h2, h4, hmb, fun i hi => (ha i hi).1, ?_, ?_,
    fun i _ => ⟨(hdist i).1.symm, (hdist i).2.1.symm, (hdist i).2.2⟩, fun i _ => hmax i, htri,
    hfour', ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Spectral.wsum_pad]
    exact hs i hi
  · intro i hi j
    rcases j with j | j
    · exact hw i hi j
    · exact le_rfl
  · intro i hi
    rw [hfirst r i hi]
    exact (congrArg (fun t => means (Conditioned.draws P hx ν hp) (castShore P) i * t)
      (Spectral.first_pad lam hqt (Spectral.wts (designated (castShore P) S)
        (fun U => Spectral.countSet (outer (castShore P) U)) V lam
        (means (Conditioned.draws P hx ν hp) (castShore P))) i (r i))).symm
  · intro i hi
    rw [hsecond r R c (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) a i hi]
    exact (Spectral.second_pad lam hqt (Spectral.wts (designated (castShore P) S)
        (fun U => Spectral.countSet (outer (castShore P) U)) V lam
        (means (Conditioned.draws P hx ν hp) (castShore P)))
      (Spectral.amp (designated (castShore P) S)
        (fun U => Spectral.countSet (outer (castShore P) U)) V lam
        (means (Conditioned.draws P hx ν hp) (castShore P))) i
      (means (Conditioned.draws P hx ν hp) (castShore P) i) (r i) R c
      (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i)).symm
  · rw [hocc, Spectral.occ_pad]
  · intro i hi z hz hz1
    refine RestLaw.test_of_binomial hqt' t1 (t2 i) (t3 i) z (fun k m y hy0 hy1 hk => ?_)
    obtain ⟨d12, d13, d23⟩ := hdist i
    have hsplit : ∑ j, Spectral.padQ lam j = Spectral.padQ lam t1 + Spectral.padQ lam (t2 i) +
        Spectral.padQ lam (t3 i) +
        ∑ j ∈ TrialMatrix.rest t1 (t2 i) (t3 i), Spectral.padQ lam j := by
      have n3 : t3 i ∉ TrialMatrix.rest t1 (t2 i) (t3 i) := TrialMatrix.t3_not_rest
      have n2 : t2 i ∉ insert (t3 i) (TrialMatrix.rest t1 (t2 i) (t3 i)) := by
        simp [TrialMatrix.rest, d23]
      have n1 : t1 ∉ insert (t2 i) (insert (t3 i) (TrialMatrix.rest t1 (t2 i) (t3 i))) := by
        simp [TrialMatrix.rest, Ne.symm d12, Ne.symm d13]
      rw [TrialMatrix.univ_split (t1 := t1) (t2 := t2 i) (t3 := t3 i), sum_insert n1,
        sum_insert n2, sum_insert n3]
      ring
    have h01 := hqt' t1
    have h03 := hqt' (t3 i)
    exact htest' i hi (1 - Spectral.padQ lam t1) (Spectral.padQ lam (t2 i))
      (Spectral.padQ lam (t3 i)) k m y (by linarith) (by linarith) h03.1 (hord i)
      (by rw [sub_sub_cancel]; exact ht1 _ (mem_univ _)) hy0 hy1
      (by rw [sub_sub_cancel]; exact hq1) (by rw [sub_sub_cancel, hMlam, hsplit, hk]) z hz hz1

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The four-exit layer at every eligible region of positive award. -/
def FourLayerAll (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.FourLayer H.regionList hx ν (rootFree R.P) hp

/-- The remaining eight-coordinate test at every eligible region of positive award. -/
def TestBinAll (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.TestBin H.regionList hx ν (Stage.nonmixed (Grid.excess x R.P)) (rootFree R.P) hp

theorem trialInputsAll_of_testBin (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h4 : H.FourLayerAll ν) (ht : H.TestBinAll ν) : H.TrialInputsAll ν := by
  intro R hR hpos hp
  obtain ⟨he, hne, _, hlt⟩ := scheduled_P R hR
  have hD : Stage.castShore (rootFree R.P) ∈ d.nodes := he.symm ▸ node_region R
  exact Stage.trialInputs_of_testBin H.regionList hx ν hν hD hne hlt hp (h4 R hR hpos hp)
    (ht R hR hpos hp)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **The exterior ledger from the four-exit layer and the remaining eight-coordinate test**
at a max-entropy limit. -/
theorem exteriorOpen_of_testBin (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧
      L.FourLayerAll ν ∧ L.TestBinAll ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, h4, ht⟩ := h
  exact exteriorOpen_of_trials hn hc unit ⟨ν, hν, L.trialInputsAll_of_testBin ν hν h4 ht⟩

end Reservations.Assembly
