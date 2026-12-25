import Reservations.DetCond

/-!
# The determinantal law of `Conditioned.draws` (step d)

* `det_joint`: the independent product of two determinantal laws, on the disjoint union of
  their ground sets, is determinantal with the block-diagonal kernel;
* `det_single`: a single random choice `{l}` with probabilities `π` is determinantal with the
  rank-one projection kernel `v vᵀ`, `v = √π`;
* `psd_fromBlocks`, `contraction_fromBlocks`: block-diagonal kernels stay positive semidefinite
  contractions;
* `det_onRegion`: the conditioned tree law `onRegion μ P hp` of a max-entropy limit, with its
  edge set, is determinantal with a positive semidefinite contraction kernel (step b);
* `draws_det`: hence `Conditioned.draws` with `X(T,i,j) = T ⊔ {i} ⊔ {j}` on
  `(Edge n ⊕ RootLabel n) ⊕ RootLabel n` is determinantal with a positive semidefinite
  contraction kernel;
* `total_card`: every count `total D` of `draws` is `|X ∩ C D|` for an explicit `C D`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix TSPGap
open Reservations.Exterior.Trees Reservations.Exterior.Trees.Count
open scoped Classical

section
variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem psd_fromBlocks {A : Matrix E E ℝ} {B : Matrix F F ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (fromBlocks A 0 0 B).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, fromBlocks_conjTranspose, hA.1, hB.1, conjTranspose_zero, conjTranspose_zero]
  · rw [fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, star_trivial]
    have e : x ⬝ᵥ Sum.elim (A *ᵥ (x ∘ Sum.inl)) (B *ᵥ (x ∘ Sum.inr)) =
        (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp]
    rw [e]
    exact add_nonneg (form_nonneg hA _) (form_nonneg hB _)

theorem contraction_fromBlocks {A : Matrix E E ℝ} {B : Matrix F F ℝ} (hA : (1 - A).PosSemidef)
    (hB : (1 - B).PosSemidef) : (1 - fromBlocks A 0 0 B).PosSemidef := by
  have e : (1 : Matrix (E ⊕ F) (E ⊕ F) ℝ) - fromBlocks A 0 0 B = fromBlocks (1 - A) 0 0 (1 - B) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  rw [e]
  exact psd_fromBlocks hA hB

theorem block_det (K1 : Matrix E E ℝ) (K2 : Matrix F F ℝ) (z : E ⊕ F → ℝ) :
    (1 + fromBlocks K1 0 0 K2 * (diagonal z - 1)).det =
      (1 + K1 * (diagonal (z ∘ Sum.inl) - 1)).det * (1 + K2 * (diagonal (z ∘ Sum.inr) - 1)).det := by
  have e : (1 : Matrix (E ⊕ F) (E ⊕ F) ℝ) + fromBlocks K1 0 0 K2 * (diagonal z - 1) =
      fromBlocks (1 + K1 * (diagonal (z ∘ Sum.inl) - 1)) 0 0
        (1 + K2 * (diagonal (z ∘ Sum.inr) - 1)) := by
    have hz : diagonal z - 1 = fromBlocks (diagonal (z ∘ Sum.inl) - 1) 0 0
        (diagonal (z ∘ Sum.inr) - 1) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [diagonal_apply, Matrix.one_apply]
    rw [hz, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add]
    simp
  rw [e, det_fromBlocks_zero₂₁]

end

section
variable {Ω Γ E F : Type} [Fintype Ω] [Fintype Γ] [Fintype E] [Fintype F] [DecidableEq E]
  [DecidableEq F]

/-- **Independent products of determinantal laws are determinantal**, with the block-diagonal
kernel on the disjoint union. -/
theorem det_joint {q1 : Law Ω} {q2 : Law Γ} {X1 : Ω → Finset E} {X2 : Γ → Finset F}
    {K1 : Matrix E E ℝ} {K2 : Matrix F F ℝ} (h1 : Determinantal q1 X1 K1)
    (h2 : Determinantal q2 X2 K2) :
    Determinantal (joint q1 q2) (fun w => (X1 w.1).disjSum (X2 w.2)) (fromBlocks K1 0 0 K2) := by
  intro z
  rw [block_det, ← h1 (z ∘ Sum.inl), ← h2 (z ∘ Sum.inr), joint_avg]
  simp only [prod_disjSum, Function.comp]
  rw [← q1.avg_mul_const]
  congr 1
  funext a
  rw [q2.avg_smul]

/-- **A single random choice is determinantal**, with the rank-one projection `v vᵀ`,
`v = √π`. -/
theorem det_single {L : Type} [Fintype L] [DecidableEq L] (q : Law L) :
    Determinantal q (fun l => {l})
      (replicateCol Unit (fun l => Real.sqrt (q.mass l)) *
        replicateRow Unit (fun l => Real.sqrt (q.mass l))) := by
  intro z
  set v : L → ℝ := fun l => Real.sqrt (q.mass l) with hv
  have hvv : ∀ l, v l * v l = q.mass l := fun l => Real.mul_self_sqrt (q.nonneg l)
  rw [Matrix.mul_assoc, det_one_add_mul_comm, det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
    replicateCol_apply, Matrix.sub_apply, diagonal_apply, Matrix.one_apply, prod_singleton]
  unfold Law.avg
  have hs : ∀ x : L, ∑ x_1 : L, v x_1 * ((if x_1 = x then z x_1 else 0) -
      (if x_1 = x then 1 else 0)) = v x * (z x - 1) := by
    intro x
    rw [Fintype.sum_eq_single x]
    · simp
    · intro l hl; simp [hl]
  simp_rw [hs]
  have hsum : ∑ x : L, v x * (z x - 1) * v x = ∑ l, q.mass l * z l - 1 := by
    have h1 : ∑ x : L, v x * (z x - 1) * v x = ∑ l, (q.mass l * z l - q.mass l) :=
      sum_congr rfl fun l _ => by rw [← hvv l]; ring
    rw [h1, sum_sub_distrib, q.normalized]
  rw [hsum]
  ring

/-- The kernel of a single random choice. -/
def singleKernel {L : Type} [Fintype L] (q : Law L) : Matrix L L ℝ :=
  replicateCol Unit (fun l => Real.sqrt (q.mass l)) *
    replicateRow Unit (fun l => Real.sqrt (q.mass l))

theorem single_proj {L : Type} [Fintype L] [DecidableEq L] (q : Law L) :
    (singleKernel q).PosSemidef ∧ (1 - singleKernel q).PosSemidef := by
  set K := singleKernel q with hK
  set v : L → ℝ := fun l => Real.sqrt (q.mass l) with hv
  have hvv : v ⬝ᵥ v = 1 := by
    rw [← q.normalized]
    exact sum_congr rfl fun l _ => Real.mul_self_sqrt (q.nonneg l)
  apply psd_of_proj
  · simp only [hK, singleKernel, transpose_mul, transpose_replicateCol, transpose_replicateRow]
  · simp only [hK, singleKernel]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (replicateRow Unit v),
      replicateRow_mul_replicateCol, hvv]
    ext i j
    simp [Matrix.mul_apply]

end

/-! ### The conditioned tree law -/

section
variable {n : ℕ} {y : Vec n}

/-- **The conditioned tree law of a max-entropy limit is determinantal.** -/
theorem det_onRegion (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ) (P : Finset (Fin n))
    (hP : P.Nonempty) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    ∃ K : Matrix (Edge n) (Edge n) ℝ, K.PosSemidef ∧ (1 - K).PosSemidef ∧
      Determinantal (onRegion μ P hp) (fun T => T.val) K := by
  obtain ⟨K, hK, hK1, hdet⟩ := detProb_cond_maxEntropy hμ P hP hp
  refine ⟨K, hK, hK1, fun z => ?_⟩
  rw [← hdet z]
  unfold Law.avg onRegion
  simp only
  have hsub : ∑ T ∈ treeFamily n, (if InducesTreeOn P T then
      μ.prob T / μ.probEvent (InducesTreeOn P) else 0) * ∏ e ∈ T, z e =
      ∑ T, (if InducesTreeOn P T then
      μ.prob T / μ.probEvent (InducesTreeOn P) else 0) * ∏ e ∈ T, z e := by
    apply sum_subset (subset_univ _)
    intro T _ hT
    have : ¬ InducesTreeOn P T := fun h => hT (by simp [treeFamily, h.1])
    simp [this]
  rw [← hsub, ← sum_coe_sort (treeFamily n)]
  refine sum_congr rfl fun T _ => ?_
  simp only [asLaw]
  split_ifs <;> ring

end

/-! ### `Conditioned.draws` -/

section
variable {n : ℕ} {x : Vec (n+1)}

/-- The present labels of a draw: the tree edges and the two root labels. -/
def drawSet (z : Triple n) : Finset ((Edge n ⊕ RootLabel n) ⊕ RootLabel n) :=
  (z.1.1.val.disjSum {z.1.2}).disjSum {z.2}

/-- **`Conditioned.draws` is determinantal** with a positive semidefinite contraction kernel. -/
theorem draws_det (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) :
    ∃ K : Matrix ((Edge n ⊕ RootLabel n) ⊕ RootLabel n) ((Edge n ⊕ RootLabel n) ⊕ RootLabel n) ℝ,
      K.PosSemidef ∧ (1 - K).PosSemidef ∧
      Determinantal (Conditioned.draws P hx ν hp) drawSet K := by
  obtain ⟨Kt, ht, ht1, hdt⟩ := det_onRegion ν hν P hP hp
  obtain ⟨hr, hr1⟩ := single_proj (rootLaw hx)
  refine ⟨fromBlocks (fromBlocks Kt 0 0 (singleKernel (rootLaw hx))) 0 0
      (singleKernel (rootLaw hx)),
    psd_fromBlocks (psd_fromBlocks ht hr) hr,
    contraction_fromBlocks (contraction_fromBlocks ht1 hr1) hr1, ?_⟩
  have h1 := det_joint hdt (det_single (rootLaw hx))
  have h2 := det_joint h1 (det_single (rootLaw hx))
  exact h2

/-- The labels counted by `total D`. -/
def countSet (D : Finset (Edge (n+1))) : Finset ((Edge n ⊕ RootLabel n) ⊕ RootLabel n) :=
  ((lifted D).disjSum (univ.filter fun l : RootLabel n => l.val ∈ D)).disjSum
    (univ.filter fun l : RootLabel n => l.val ∈ D)

/-- **Every count of a draw is a count of present labels.** -/
theorem total_card (D : Finset (Edge (n+1))) (z : Triple n) :
    total D z = (drawSet z ∩ countSet D).card := by
  rw [total_eq D]
  unfold plus drawSet countSet
  have hinter : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (s s' : Finset α) (t t' : Finset β),
      (s.disjSum t) ∩ (s'.disjSum t') = (s ∩ s').disjSum (t ∩ t') := by
    intro α β _ _ s s' t t'
    ext a
    rcases a with a | a <;> simp
  rw [hinter, hinter, card_disjSum, card_disjSum]
  have hb : ∀ l : RootLabel n, bit D l = (({l} : Finset (RootLabel n)) ∩
      univ.filter fun l : RootLabel n => l.val ∈ D).card := by
    intro l
    unfold bit
    by_cases hl : l.val ∈ D
    · rw [if_pos hl, show ({l} : Finset (RootLabel n)) ∩ univ.filter (fun l : RootLabel n =>
        l.val ∈ D) = {l} by ext m; simp; intro h; rw [h]; exact hl, card_singleton]
    · rw [if_neg hl, show ({l} : Finset (RootLabel n)) ∩ univ.filter (fun l : RootLabel n =>
        l.val ∈ D) = ∅ by ext m; simp; intro h; rw [h]; exact hl, card_empty]
  rw [← hb, ← hb]
  rfl

end

end Reservations.Exterior.Spectral
