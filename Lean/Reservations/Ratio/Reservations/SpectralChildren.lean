import Reservations.SpectralOcc

/-!
# The derivative and occupancy inputs for a sublist of children

The designated exits `Sx` are the disjoint union of the exit sets `C i` of the children `i ∈ S`,
and the child counts are `N_i = |X ∩ C i|`. Under a determinantal exit law with an orthogonal
diagonalization `K_Sx = V diag(λ) Vᵀ`, `children_inputs` gives, in the form of
`Single.endpoint_hit` (and of `Stage.TrialInputs`), with `h_ij = λ_j A^i_jj / μ_i`,
`A^i_jk = ∑_{e ∈ C i} V_ej V_ek`:

* `∑_{i ∈ S} N_i = |X ∩ Sx|`;
* the occupancy identity `P(∑ N_i > 0) = 1 − ∏ (1 − λ_j)`;
* for each child of positive mean: the `first` and `second` inputs (with `ChildMatrix.Lfun`,
  `ChildMatrix.Dfun` over the trial law of `λ`, and `A_ijk = √(λ_j λ_k) A^i_jk`), and the weights
  `h_i` are nonnegative with sum one.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix

variable {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]

/-- The child's exit set as a subset of the designated exits. -/
def childIn (Sx C : Finset E) : Finset Sx := C.subtype (· ∈ Sx)

theorem childIn_map {Sx C : Finset E} (hC : C ⊆ Sx) :
    (childIn Sx C).map (Function.Embedding.subtype _) = C := by
  rw [childIn, subtype_map, filter_true_of_mem fun x hx => hC hx]

theorem children_inputs {I : Type} [DecidableEq I] (q : Law Ω) (S : Finset I)
    (N : Ω → I → ℕ) (X : Ω → Finset E) (K : Matrix E E ℝ) (hdet : Determinantal q X K)
    (Sx : Finset E) (C : I → Finset E) (hC : ∀ i ∈ S, C i ⊆ Sx)
    (hdisj : (S : Set I).PairwiseDisjoint C) (hcover : Sx = S.biUnion C)
    (hcount : ∀ w, ∀ i ∈ S, N w i = (X w ∩ C i).card)
    (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (hl : ∀ j, lam j ∈ Set.Icc (0:ℝ) 1)
    (hV : Vᵀ * V = 1) (hK : sub K Sx = V * diagonal lam * Vᵀ) (r R c M a : I → ℝ) :
    (∀ w, ∑ i ∈ S, N w i = (X w ∩ Sx).card) ∧
    q.avg (fun w => Single.occ (∑ i ∈ S, N w i)) = 1 - ∏ j, (1 - lam j) ∧
    ∀ i ∈ S, 0 < q.avg (fun w => (N w i : ℝ)) →
      (q.avg (fun w => (N w i : ℝ) * Single.lengthCharge (r i) (∑ i ∈ S, N w i)) =
        q.avg (fun w => (N w i : ℝ)) *
          ∑ j, (lam j * (∑ s ∈ childIn Sx (C i), V s j ^ 2) / q.avg (fun w => (N w i : ℝ))) *
            ChildMatrix.Lfun (trialLaw lam hl) (fun T => T) (r i) j) ∧
      (q.avg (fun w => (Single.ordered (N w i) : ℝ) *
          Single.charge (r i) (R i) (c i) (M i) (a i) (∑ i ∈ S, N w i)) =
        ∑ j, ∑ k, (q.avg (fun w => (N w i : ℝ)) ^ 2 *
          (lam j * (∑ s ∈ childIn Sx (C i), V s j ^ 2) / q.avg (fun w => (N w i : ℝ))) *
          (lam k * (∑ s ∈ childIn Sx (C i), V s k ^ 2) / q.avg (fun w => (N w i : ℝ))) -
          (Real.sqrt (lam j * lam k) * (∑ s ∈ childIn Sx (C i), V s j * V s k)) ^ 2) *
          ChildMatrix.Dfun (trialLaw lam hl) (fun T => T) (r i) (R i) (c i) (M i) (a i) j k) ∧
      (∑ j, lam j * (∑ s ∈ childIn Sx (C i), V s j ^ 2) / q.avg (fun w => (N w i : ℝ)) = 1) ∧
      (∀ j, 0 ≤ lam j * (∑ s ∈ childIn Sx (C i), V s j ^ 2) / q.avg (fun w => (N w i : ℝ))) := by
  have hsum : ∀ w, ∑ i ∈ S, N w i = (X w ∩ Sx).card := by
    intro w
    rw [hcover, inter_biUnion, card_biUnion]
    · exact sum_congr rfl fun i hi => hcount w i hi
    · intro i hi j hj hij
      exact Disjoint.mono inter_subset_right inter_subset_right (hdisj hi hj hij)
  refine ⟨hsum, ?_, ?_⟩
  · simp_rw [hsum]
    exact occ_spectral hdet Sx V lam hV hK
  intro i hi hm
  have hmap := childIn_map (hC i hi)
  have hN : ∀ w, (N w i : ℝ) = ((X w ∩ (childIn Sx (C i)).map
      (Function.Embedding.subtype _)).card : ℝ) := by
    intro w; rw [hmap, hcount w i hi]
  have hm' : 0 < q.avg (fun w => ((X w ∩ (childIn Sx (C i)).map
      (Function.Embedding.subtype _)).card : ℝ)) := by
    simpa only [hN] using hm
  have hmeq : q.avg (fun w => (N w i : ℝ)) = q.avg (fun w => ((X w ∩ (childIn Sx (C i)).map
      (Function.Embedding.subtype _)).card : ℝ)) := by simp only [hN]
  obtain ⟨f1, f2, f3⟩ := first_input hdet Sx V lam hl hV hK (childIn Sx (C i)) (r i) hm'
  have s1 := second_input hdet Sx V lam hl hV hK (childIn Sx (C i)) (r i) (R i) (c i) (M i)
    (a i) hm'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmeq, ← f1]
    congr 1
    funext w
    rw [hN w, hsum w]
  · rw [hmeq, ← s1]
    congr 1
    funext w
    rw [hsum w, hcount w i hi, hmap]
  · rw [hmeq]; exact f2
  · rw [hmeq]; exact f3

end Reservations.Exterior.Spectral
