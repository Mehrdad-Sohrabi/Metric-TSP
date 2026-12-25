import Reservations.SpectralChildren
import Reservations.DenseWiring

/-!
# Bridge from the spectral inputs to `Stage.TrialInputs`

* `trialLaw_mass_eq`, `trialLaw_avg_eq`, `Lfun_eq`, `Dfun_eq`: `Spectral.trialLaw` and
  `TrialMatrix.trialLaw` have the same masses (both are `∏_{U} q · ∏_{univ∖U} (1−q)`), so the
  draft's `L` and `D` agree.
* `wts`, `amp`: the weights `h_ij = λ_j A^i_jj/μ_i` and amplitudes `A_ijk = √(λ_jλ_k) A^i_jk`,
  extended to a child of zero mean by uniform weights and zero amplitudes (both derivative
  formulas then read `0 = 0`).
* `spectral_inputs`: from a determinantal representation of the designated exits of a sublist,
  with an orthogonal diagonalization of its kernel, the components `hs, hw, hfirst, hsecond, hocc`
  of `Stage.TrialInputs` for the trials `λ`, in exactly that syntax.
* `spectral_top`: the largest trial, `λ_{t₁} ≥ 1 + M − p` (forced exit, `K ⪰ 0`).
* `Stage.SpectralRest`, `Stage.trialInputs_of_spectral`: `TrialInputs` from, per sublist, the
  spectral data and the rest of `TrialInputs` (parameters, distinguished trials, the two
  exceptional layers, the eight-coordinate test) for those trials and weights;
  `Assembly.exteriorOpen_of_spectral`: hence `ExteriorOpen`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix

variable {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]

section
variable {J : Type} [Fintype J] [DecidableEq J]

theorem trialLaw_mass_eq (a : J → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    (trialLaw a ha).mass = (TrialMatrix.trialLaw a hb).mass := rfl

theorem trialLaw_avg_eq (a : J → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (F : Finset J → ℝ) :
    (trialLaw a ha).avg F = (TrialMatrix.trialLaw a hb).avg F := by
  unfold Law.avg
  rw [trialLaw_mass_eq a ha hb]

theorem Lfun_eq (a : J → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (r : ℝ) (j : J) :
    ChildMatrix.Lfun (trialLaw a ha) (fun T => T) r j =
      ChildMatrix.Lfun (TrialMatrix.trialLaw a hb) id r j := by
  unfold ChildMatrix.Lfun
  exact trialLaw_avg_eq a ha hb _

theorem Dfun_eq (a : J → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (r R c M b : ℝ) (j k : J) :
    ChildMatrix.Dfun (trialLaw a ha) (fun T => T) r R c M b j k =
      ChildMatrix.Dfun (TrialMatrix.trialLaw a hb) id r R c M b j k := by
  unfold ChildMatrix.Dfun
  split_ifs
  · exact trialLaw_avg_eq a ha hb _
  · rfl

end

/-! ### Weights and amplitudes, with a zero-mean fallback -/

section
variable {I : Type}

/-- `h_ij = λ_j A^i_jj / μ_i`, uniform on a child of zero mean. -/
def wts (Sx : Finset E) (C : I → Finset E) (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (m : I → ℝ)
    (i : I) (j : Sx) : ℝ :=
  if 0 < m i then lam j * (∑ s ∈ childIn Sx (C i), V s j ^ 2) / m i
  else 1 / (Fintype.card Sx : ℝ)

/-- `A_ijk = √(λ_j λ_k) A^i_jk`, zero on a child of zero mean. -/
def amp (Sx : Finset E) (C : I → Finset E) (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (m : I → ℝ)
    (i : I) (j k : Sx) : ℝ :=
  if 0 < m i then Real.sqrt (lam j * lam k) * (∑ s ∈ childIn Sx (C i), V s j * V s k) else 0

/-- A count of zero mean vanishes almost surely. -/
theorem count_zero_ae (q : Law Ω) (N : Ω → ℕ) (hm : q.avg (fun w => (N w : ℝ)) ≤ 0) :
    ∀ w, q.mass w ≠ 0 → N w = 0 := by
  intro w hw
  have hz : ∀ v ∈ (univ : Finset Ω), 0 ≤ q.mass v * (N v : ℝ) :=
    fun v _ => mul_nonneg (q.nonneg v) (Nat.cast_nonneg _)
  have hsum : ∑ v, q.mass v * (N v : ℝ) = 0 :=
    le_antisymm hm (sum_nonneg hz)
  have := (sum_eq_zero_iff_of_nonneg hz).mp hsum w (mem_univ w)
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hw
  · exact_mod_cast h0

/-- On a child of zero mean, any average weighted by a function of its count vanishing at
zero is zero. -/
theorem avg_vanish (q : Law Ω) (N : Ω → ℕ) (hm : q.avg (fun w => (N w : ℝ)) ≤ 0)
    (g : ℕ → ℝ) (hg : g 0 = 0) (G : Ω → ℝ) : q.avg (fun w => g (N w) * G w) = 0 := by
  refine sum_eq_zero fun w _ => ?_
  by_cases hw : q.mass w = 0
  · rw [hw, zero_mul]
  · show q.mass w * (g (N w) * G w) = 0
    rw [count_zero_ae q N hm w hw, hg, zero_mul, mul_zero]

end

section
variable {I : Type} [DecidableEq I] {q : Law Ω}

/-- **The spectral components of `Stage.TrialInputs`**: weights, the two derivative formulas
and the occupancy identity, for the trials `λ` of an orthogonal diagonalization of the kernel on
the designated exits `Sx = ⋃_{i ∈ S} C i`. -/
theorem spectral_inputs (S : Finset I) (N : Ω → I → ℕ) (X : Ω → Finset E) (K : Matrix E E ℝ)
    (hdet : Determinantal q X K) (Sx : Finset E) (C : I → Finset E) (hC : ∀ i ∈ S, C i ⊆ Sx)
    (hdisj : (S : Set I).PairwiseDisjoint C) (hcover : Sx = S.biUnion C)
    (hcount : ∀ w, ∀ i ∈ S, N w i = (X w ∩ C i).card) (hne : Sx.Nonempty)
    (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1)
    (hV : Vᵀ * V = 1) (hK : sub K Sx = V * diagonal lam * Vᵀ) :
    let m : I → ℝ := fun i => q.avg (fun w => (N w i : ℝ))
    let hqt : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1 := fun j => hl j
    (∀ i ∈ S, ∑ j, wts Sx C V lam m i j = 1) ∧ (∀ i ∈ S, ∀ j, 0 ≤ wts Sx C V lam m i j) ∧
    (∀ r : I → ℝ, ∀ i ∈ S, q.avg (fun w => (N w i : ℝ) *
        Single.lengthCharge (r i) (∑ i ∈ S, N w i)) =
      m i * ∑ j, wts Sx C V lam m i j * ChildMatrix.Lfun (TrialMatrix.trialLaw lam hqt) id (r i) j) ∧
    (∀ (r : I → ℝ) (R c M : ℝ) (a : I → ℝ), ∀ i ∈ S, q.avg (fun w =>
        (Single.ordered (N w i) : ℝ) * Single.charge (r i) R c M (a i) (∑ i ∈ S, N w i)) =
      ∑ j, ∑ k, (m i ^ 2 * wts Sx C V lam m i j * wts Sx C V lam m i k -
        amp Sx C V lam m i j k ^ 2) *
        ChildMatrix.Dfun (TrialMatrix.trialLaw lam hqt) id (r i) R c M (a i) j k) ∧
    q.avg (fun w => Single.occ (∑ i ∈ S, N w i)) = 1 - ∏ j, (1 - lam j) := by
  intro m hqt
  have hcard : (0:ℝ) < Fintype.card Sx := by
    obtain ⟨e, he⟩ := hne
    exact_mod_cast (Fintype.card_pos_iff (α := Sx)).mpr ⟨⟨e, he⟩⟩
  have hm0 : ∀ i, 0 ≤ m i := fun i =>
    sum_nonneg fun w _ => mul_nonneg (q.nonneg w) (Nat.cast_nonneg _)
  obtain ⟨hsum, hocc, hch⟩ := children_inputs q S N X K hdet Sx C hC hdisj hcover hcount V lam hl
    hV hK (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  refine ⟨?_, ?_, ?_, ?_, hocc⟩
  · intro i hi
    by_cases hp : 0 < m i
    · simp only [wts, if_pos hp]
      exact (hch i hi hp).2.2.1
    · simp only [wts, if_neg hp, sum_const, card_univ, nsmul_eq_mul]
      field_simp
  · intro i hi j
    by_cases hp : 0 < m i
    · simp only [wts, if_pos hp]
      exact (hch i hi hp).2.2.2 j
    · simp only [wts, if_neg hp]
      positivity
  · intro r i hi
    by_cases hp : 0 < m i
    · obtain ⟨f1, -, -, -⟩ := children_inputs q S N X K hdet Sx C hC hdisj hcover hcount V lam hl
        hV hK r (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) |>.2.2 i hi hp
      rw [f1]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      simp only [wts, if_pos hp]
      rw [Lfun_eq lam hl hqt]
    · have hle : m i ≤ 0 := le_of_not_gt hp
      rw [show m i = 0 from le_antisymm hle (hm0 i), zero_mul]
      exact avg_vanish q (fun w => N w i) hle (fun k => (k : ℝ)) (by simp) _
  · intro r R c M a i hi
    by_cases hp : 0 < m i
    · obtain ⟨-, s1, -, -⟩ := children_inputs q S N X K hdet Sx C hC hdisj hcover hcount V lam hl
        hV hK r (fun _ => R) (fun _ => c) (fun _ => M) a |>.2.2 i hi hp
      rw [s1]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp only [wts, amp, if_pos hp]
      rw [Dfun_eq lam hl hqt]
    · have hle : m i ≤ 0 := le_of_not_gt hp
      rw [avg_vanish q (fun w => N w i) hle (fun k => (Single.ordered k : ℝ))
        (by simp [Single.ordered]) _]
      symm
      have hmi : m i = 0 := le_antisymm hle (hm0 i)
      refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
      have hA : amp Sx C V lam m i j k = 0 := by simp only [amp, if_neg hp]
      rw [hA, hmi]
      ring

/-- **The largest trial** for the same data: with a forced exit and `K ⪰ 0`,
`λ_{t₁} ≥ 1 + ∑_{i ∈ S} μ_i − E|X|` for some `t₁` (when this is positive). -/
theorem spectral_top (S : Finset I) (N : Ω → I → ℕ) (X : Ω → Finset E) (K : Matrix E E ℝ)
    (hdet : Determinantal q X K) (hK0 : K.PosSemidef)
    (hforce : ∀ w, q.mass w ≠ 0 → (X w).Nonempty) (Sx : Finset E) (C : I → Finset E)
    (hdisj : (S : Set I).PairwiseDisjoint C) (hcover : Sx = S.biUnion C)
    (hcount : ∀ w, ∀ i ∈ S, N w i = (X w ∩ C i).card)
    (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (hV : Vᵀ * V = 1) (hK : sub K Sx = V * diagonal lam * Vᵀ)
    (hpos : 0 < 1 + ∑ i ∈ S, q.avg (fun w => (N w i : ℝ)) - q.avg (fun w => ((X w).card : ℝ))) :
    ∃ t1, 1 + ∑ i ∈ S, q.avg (fun w => (N w i : ℝ)) - q.avg (fun w => ((X w).card : ℝ)) ≤
      lam t1 := by
  have hsum : ∀ w, ∑ i ∈ S, N w i = (X w ∩ Sx).card := by
    intro w
    rw [hcover, inter_biUnion, card_biUnion]
    · exact sum_congr rfl fun i hi => hcount w i hi
    · intro i hi j hj hij
      exact Disjoint.mono inter_subset_right inter_subset_right (hdisj hi hj hij)
  have hM : ∑ i ∈ S, q.avg (fun w => (N w i : ℝ)) = q.avg (fun w => ((X w ∩ Sx).card : ℝ)) := by
    rw [← q.avg_sum S (fun i w => (N w i : ℝ))]
    congr 1
    funext w
    rw [← hsum w, Nat.cast_sum]
  rw [hM] at hpos ⊢
  exact top_spectral hdet hK0 hforce Sx V lam hV hK hpos

end

end Reservations.Exterior.Spectral

namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical Matrix

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- The rest of `TrialInputs` at `(S, r)` for given trials `qt` and weights `h`: the parameters,
the distinguished trials, the two exceptional layers and the eight-coordinate test. -/
def SpectralRest (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (S : Finset (Shore (n+1))) (r : Shore (n+1) → ℝ) {K : Type} [Fintype K] [DecidableEq K]
    (qt : K → ℝ) (h : Shore (n+1) → K → ℝ) : Prop :=
  ∃ (t1 : K) (t2 t3 : Shore (n+1) → K) (a b : Shore (n+1) → ℝ) (R c : ℝ),
    (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ R) ∧ 0 ≤ R ∧ R ≤ 0.275 ∧ 0 ≤ c ∧ R ≤ 6*c ∧ R^2 ≤ 2*c ∧
    4*c ≤ 1 ∧
    (∀ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i ≤ b i) ∧
    (∀ i ∈ S, 0 ≤ a i) ∧
    (∀ i ∈ S, t1 ≠ t2 i ∧ t1 ≠ t3 i ∧ t2 i ≠ t3 i) ∧
    (∀ i ∈ S, ∀ j ∈ TrialMatrix.rest t1 (t2 i) (t3 i), h i j ≤ h i (t2 i) ∧ h i j ≤ h i (t3 i)) ∧
    (∀ i ∈ S, (Conditioned.draws P hx ν hp).avg (fun w => Single.tripleError
      (exits (castShore P) w) (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) a
      i (∑ i ∈ S, exits (castShore P) w i)) ≤ 0) ∧
    (Conditioned.draws P hx ν hp).avg (fun w => Single.fourError S (exits (castShore P) w)
      (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) a
      (∑ i ∈ S, exits (castShore P) w i)) ≤ 0 ∧
    (∀ i ∈ S, ∀ z : Fin 8 → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j = 1 →
      0 ≤ BinomialLaw.test (exitMean x ν P)
        (Single.payment (firstPrice s (excess x P) x (castShore P) i)
          (kinkPrice s (excess x P) x (castShore P) i)
          (breakAt s (excess x P) x (castShore P) i) (r i))
        (1 - qt t1) (qt (t2 i)) (qt (t3 i)) (TrialMatrix.pyOf qt t1 (t2 i) (t3 i)) (b i) (r i)
        R c (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i) z)

/-- Per sublist: a determinantal representation of the designated exits of the children with an
orthogonal diagonalization of its kernel, and the rest of `TrialInputs` for its trials. -/
def SpectralInputs (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
  ∀ S ⊆ L.children (castShore P),
    rangeCut (exitMean x ν P) < ∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i →
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (X : Triple n → Finset E)
      (K : Matrix E E ℝ) (Sx : Finset E) (C : Shore (n+1) → Finset E) (V : Matrix Sx Sx ℝ)
      (lam : Sx → ℝ),
      Spectral.Determinantal (Conditioned.draws P hx ν hp) X K ∧ (∀ i ∈ S, C i ⊆ Sx) ∧
      (S : Set (Shore (n+1))).PairwiseDisjoint C ∧ Sx = S.biUnion C ∧
      (∀ w, ∀ i ∈ S, exits (castShore P) w i = (X w ∩ C i).card) ∧ Sx.Nonempty ∧
      (∀ j, lam j ∈ Set.Icc (0:ℝ) 1) ∧ Vᵀ * V = 1 ∧
      Spectral.sub K Sx = V * Matrix.diagonal lam * Vᵀ ∧
      ∀ r : Shore (n+1) → ℝ, (∀ i ∈ S, r i = 0 ∨ r i = breakAt s (excess x P) x (castShore P) i) →
        SpectralRest hx ν s P hp S r lam
          (Spectral.wts Sx C V lam (means (Conditioned.draws P hx ν hp) (castShore P)))

/-- **`TrialInputs` from the spectral inputs**: the weights, both derivative formulas and the
occupancy identity are discharged by `Spectral.spectral_inputs`. -/
theorem trialInputs_of_spectral {s : Stage} {P : Shore n}
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (h : SpectralInputs L hx ν s P hp) :
    TrialInputs L hx ν s P hp := by
  intro S hS hM r hr
  obtain ⟨E, hE, hdE, X, K, Sx, C, V, lam, hdet, hC, hdisj, hcover, hcount, hne, hl, hV, hK,
    hrest⟩ := h S hS hM
  obtain ⟨t1, t2, t3, a, b, R, c, hrR, hR0, hRu, hc0, h1, h2, h4, hmb, ha, hdist, hmax, htri,
    hfour, htest⟩ := hrest r hr
  obtain ⟨hs, hw, hfirst, hsecond, hocc⟩ := Spectral.spectral_inputs S (exits (castShore P)) X K
    hdet Sx C hC hdisj hcover hcount hne V lam hl hV hK
  exact ⟨Sx, inferInstance, inferInstance, lam, fun j => hl j, t1, t2, t3,
    Spectral.wts Sx C V lam (means (Conditioned.draws P hx ν hp) (castShore P)),
    Spectral.amp Sx C V lam (means (Conditioned.draws P hx ν hp) (castShore P)), a, b, R, c,
    hrR, hR0, hRu, hc0, h1, h2, h4, hmb, ha, hs, hw, hdist, hmax, htri, hfour,
    fun i hi => hfirst r i hi, fun i hi => hsecond r R c _ a i hi, hocc, htest⟩

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The spectral inputs at every eligible region of positive award. -/
def SpectralInputsAll (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.SpectralInputs H.regionList hx ν (Stage.nonmixed (Grid.excess x R.P)) (rootFree R.P) hp

theorem trialInputsAll_of_spectral (ν : TreeDist n (internal x)) (h : H.SpectralInputsAll ν) :
    H.TrialInputsAll ν :=
  fun R hR hpos hp => Stage.trialInputs_of_spectral H.regionList hx ν hp (h R hR hpos hp)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **The exterior ledger from the spectral inputs** at a max-entropy limit. -/
theorem exteriorOpen_of_spectral (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧
      L.SpectralInputsAll ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, hs⟩ := h
  exact exteriorOpen_of_trials hn hc unit ⟨ν, hν, L.trialInputsAll_of_spectral ν hs⟩

end Reservations.Assembly
