import Reservations.SpectralBridge
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Removing the diagonalization hypothesis

`Matrix.IsHermitian.spectral_theorem` gives every real symmetric matrix an orthogonal
diagonalization `A = V diag(λ) Vᵀ`, `Vᵀ V = 1` (`exists_diag`). For a positive semidefinite
contraction (`K ⪰ 0`, `1 − K ⪰ 0`) every principal submatrix has its eigenvalues in `[0,1]`
(`diag_of_contraction`), by evaluating both forms at the columns of `V`.

`Stage.DetInputs` asks per sublist only for a determinantal representation of the designated exits
with a positive semidefinite contraction kernel (no diagonalization), and the rest of
`TrialInputs` for every orthogonal diagonalization of the designated kernel;
`spectralInputs_of_det`, `Assembly.exteriorOpen_of_det`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix

section
variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Orthogonal diagonalization** of a real symmetric matrix. -/
theorem exists_diag {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ V : Matrix n n ℝ, Vᵀ * V = 1 ∧ A = V * diagonal hA.eigenvalues * Vᵀ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℝ), ?_, ?_⟩
  · have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    convert h using 3
    ext i j
    simp [diagonal_apply]

/-- The form of `A` at the `j`-th column of an orthogonal `V` with `A = V diag(λ) Vᵀ` is `λ_j`. -/
theorem form_column {A V : Matrix n n ℝ} {lam : n → ℝ} (hV : Vᵀ * V = 1)
    (hA : A = V * diagonal lam * Vᵀ) (j : n) :
    (V *ᵥ Pi.single j 1) ⬝ᵥ (A *ᵥ (V *ᵥ Pi.single j 1)) = lam j := by
  have h1 : (V *ᵥ Pi.single j 1) ⬝ᵥ (A *ᵥ (V *ᵥ Pi.single j 1)) =
      Pi.single j 1 ⬝ᵥ ((Vᵀ * A * V) *ᵥ Pi.single j 1) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (Pi.single j 1) Vᵀ,
      vecMul_transpose]
  have h2 : Vᵀ * A * V = diagonal lam := by
    rw [hA]
    simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  rw [h1, h2, mulVec_single_one, single_dotProduct, one_mul, col_apply, diagonal_apply_eq]

theorem column_norm {V : Matrix n n ℝ} (hV : Vᵀ * V = 1) (j : n) :
    (V *ᵥ Pi.single j 1) ⬝ᵥ (V *ᵥ Pi.single j 1) = 1 := by
  have := form_column (A := 1) (lam := fun _ => 1) hV
    (by rw [diagonal_one, Matrix.mul_one, mul_eq_one_comm.mp hV]) j
  simpa using this

/-- **Eigenvalues of a contraction**: if `K ⪰ 0` and `1 − K ⪰ 0`, every principal submatrix has an
orthogonal diagonalization with eigenvalues in `[0,1]`. -/
theorem diag_of_contraction {E : Type} [Fintype E] [DecidableEq E] {K : Matrix E E ℝ}
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) (Sx : Finset E) :
    ∃ (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ), (∀ j, lam j ∈ Set.Icc (0:ℝ) 1) ∧ Vᵀ * V = 1 ∧
      sub K Sx = V * diagonal lam * Vᵀ := by
  have hS : (sub K Sx).PosSemidef := hK.submatrix _
  have hS1 : (1 - sub K Sx).PosSemidef := by
    have e : (1 : Matrix Sx Sx ℝ) - sub K Sx = (1 - K).submatrix ((↑) : Sx → E) ((↑) : Sx → E) := by
      ext i j
      simp only [sub, Matrix.sub_apply, submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
    rw [e]
    exact hK1.submatrix _
  obtain ⟨V, hV, hA⟩ := exists_diag hS.1
  refine ⟨V, hS.1.eigenvalues, fun j => ⟨?_, ?_⟩, hV, hA⟩
  · rw [← form_column hV hA j]
    exact form_nonneg hS _
  · have h := form_nonneg hS1 (V *ᵥ Pi.single j 1)
    rw [sub_mulVec, one_mulVec, dotProduct_sub, column_norm hV, form_column hV hA] at h
    linarith

end

end Reservations.Exterior.Spectral

namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical Matrix

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- Per sublist: a determinantal representation of the designated exits with a positive
semidefinite contraction kernel (no diagonalization), and the rest of `TrialInputs` for every
orthogonal diagonalization of the designated kernel. -/
def DetInputs (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
  ∀ S ⊆ L.children (castShore P),
    rangeCut (exitMean x ν P) < ∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i →
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (X : Triple n → Finset E)
      (K : Matrix E E ℝ) (Sx : Finset E) (C : Shore (n+1) → Finset E),
      Spectral.Determinantal (Conditioned.draws P hx ν hp) X K ∧ K.PosSemidef ∧
      (1 - K).PosSemidef ∧ (∀ i ∈ S, C i ⊆ Sx) ∧
      (S : Set (Shore (n+1))).PairwiseDisjoint C ∧ Sx = S.biUnion C ∧
      (∀ w, ∀ i ∈ S, exits (castShore P) w i = (X w ∩ C i).card) ∧ Sx.Nonempty ∧
      ∀ (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ), Vᵀ * V = 1 →
        Spectral.sub K Sx = V * Matrix.diagonal lam * Vᵀ →
        ∀ r : Shore (n+1) → ℝ,
          (∀ i ∈ S, r i = 0 ∨ r i = breakAt s (excess x P) x (castShore P) i) →
          SpectralRest hx ν s P hp S r lam
            (Spectral.wts Sx C V lam (means (Conditioned.draws P hx ν hp) (castShore P)))

theorem spectralInputs_of_det {s : Stage} {P : Shore n} (hp : 0 < ν.probEvent (InducesTreeOn P))
    (h : DetInputs L hx ν s P hp) : SpectralInputs L hx ν s P hp := by
  intro S hS hM
  obtain ⟨E, hE, hdE, X, K, Sx, C, hdet, hK, hK1, hC, hdisj, hcover, hcount, hne, hrest⟩ :=
    h S hS hM
  obtain ⟨V, lam, hl, hV, hKd⟩ := Spectral.diag_of_contraction hK hK1 Sx
  exact ⟨E, hE, hdE, X, K, Sx, C, V, lam, hdet, hC, hdisj, hcover, hcount, hne, hl, hV, hKd,
    hrest V lam hV hKd⟩

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The determinantal inputs at every eligible region of positive award. -/
def DetInputsAll (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.DetInputs H.regionList hx ν (Stage.nonmixed (Grid.excess x R.P)) (rootFree R.P) hp

theorem spectralInputsAll_of_det (ν : TreeDist n (internal x)) (h : H.DetInputsAll ν) :
    H.SpectralInputsAll ν :=
  fun R hR hpos hp => Stage.spectralInputs_of_det H.regionList hx ν hp (h R hR hpos hp)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **The exterior ledger from the determinantal inputs** at a max-entropy limit. -/
theorem exteriorOpen_of_det (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧ L.DetInputsAll ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, hs⟩ := h
  exact exteriorOpen_of_spectral hn hc unit ⟨ν, hν, L.spectralInputsAll_of_det ν hs⟩

end Reservations.Assembly
