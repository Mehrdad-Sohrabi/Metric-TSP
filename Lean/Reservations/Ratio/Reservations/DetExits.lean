import Reservations.DetDraws
import Reservations.SpectralOcc
import Reservations.MandatoryGraph

/-!
# Restriction to the exits, and the largest trial for `draws`

* `det_restrict`: restricting a determinantal law to a label set `A` (`X ↦ X ∩ A`) is
  determinantal with the compressed kernel `P_A K P_A`, which stays a positive semidefinite
  contraction (`restrict_psd`, `restrict_contraction`);
* `sub_restrict`: on a designated set `Sx ⊆ A` the compressed kernel has the same block;
* `top_exits`: if every outcome has a label in `A` (a forced exit) and `Sx ⊆ A`, every orthogonal
  diagonalization `K_Sx = V diag(λ) Vᵀ` has a trial `λ_{t₁} ≥ 1 + E|X ∩ Sx| − E|X ∩ A|`;
* `draws_top`: for `draws` with the exit labels `A = countSet (cutEdges Q)`, the last term is the
  exit mean: `λ_{t₁} ≥ 1 + M − p` (the draft's `q₁ ≥ 1 + M − p`), given the forced exit;
  `draws_top_nonempty`: the forced exit is `Single.total_pos`, so only `P ≠ ∅` is needed.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset Matrix TSPGap
open Reservations.Exterior.Trees Reservations.Exterior.Trees.Count
open scoped Classical

variable {Ω E : Type} [Fintype Ω] [Fintype E] [DecidableEq E]

/-- The coordinate projection onto `A`. -/
def proj (A : Finset E) : Matrix E E ℝ := diagonal fun e => if e ∈ A then 1 else 0

theorem proj_mul_self (A : Finset E) : proj A * proj A = proj A := by
  rw [proj, diagonal_mul_diagonal]
  congr 1
  funext e
  split <;> simp

theorem proj_transpose (A : Finset E) : (proj A)ᵀ = proj A := diagonal_transpose _

theorem det_restrict {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}
    (h : Determinantal q X K) (A : Finset E) :
    Determinantal q (fun w => X w ∩ A) (proj A * K * proj A) := by
  intro z
  have hz := h (fun e => if e ∈ A then z e else 1)
  have hl : (fun w => ∏ e ∈ X w, (if e ∈ A then z e else 1)) = fun w => ∏ e ∈ X w ∩ A, z e := by
    funext w
    rw [prod_ite, prod_const_one, mul_one, filter_mem_eq_inter]
  rw [hl] at hz
  rw [hz]
  have hd : diagonal (fun e => if e ∈ A then z e else 1) - 1 = (diagonal z - 1) * proj A := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ A <;> simp [proj, diagonal_apply, Matrix.one_apply, hi]
    · simp [proj, diagonal_apply, Matrix.one_apply, hij]
  have hc : (diagonal z - 1) * proj A = proj A * ((diagonal z - 1) * proj A) := by
    have : (diagonal z - 1) * proj A = proj A * (diagonal z - 1) := by
      rw [proj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 2
      funext e
      ring
    rw [this, ← Matrix.mul_assoc, proj_mul_self]
  rw [hd, hc]
  have e1 : K * (proj A * ((diagonal z - 1) * proj A)) =
      (K * proj A * (diagonal z - 1)) * proj A := by simp only [Matrix.mul_assoc]
  rw [e1, det_one_add_mul_comm]
  congr 2
  simp only [Matrix.mul_assoc]

theorem restrict_psd {K : Matrix E E ℝ} (hK : K.PosSemidef) (A : Finset E) :
    (proj A * K * proj A).PosSemidef := by
  have h := hK.conjTranspose_mul_mul_same (proj A)
  rwa [conjTranspose_eq_transpose_of_trivial, proj_transpose] at h

theorem restrict_contraction {K : Matrix E E ℝ} (hK1 : (1 - K).PosSemidef) (A : Finset E) :
    (1 - proj A * K * proj A).PosSemidef := by
  have e : (1 : Matrix E E ℝ) - proj A * K * proj A =
      proj A * (1 - K) * proj A + (1 - proj A) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, proj_mul_self]
    abel
  rw [e]
  refine (restrict_psd hK1 A).add ?_
  have : (1 : Matrix E E ℝ) - proj A = diagonal fun e => if e ∈ A then 0 else 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ A <;> simp [proj, hi]
    · simp [proj, Matrix.one_apply, hij]
  rw [this]
  exact PosSemidef.diagonal fun e => by dsimp only; split <;> norm_num

theorem sub_restrict (K : Matrix E E ℝ) {A Sx : Finset E} (hS : Sx ⊆ A) :
    sub (proj A * K * proj A) Sx = sub K Sx := by
  ext i j
  have hi : (i : E) ∈ A := hS i.2
  have hj : (j : E) ∈ A := hS j.2
  simp only [sub, submatrix_apply, proj, mul_diagonal, diagonal_mul, if_pos hi, if_pos hj,
    one_mul, mul_one]

/-- **The largest trial against a forced exit set `A`.** -/
theorem top_exits {q : Law Ω} {X : Ω → Finset E} {K : Matrix E E ℝ}
    (h : Determinantal q X K) (hK : K.PosSemidef) (A : Finset E)
    (hforce : ∀ w, q.mass w ≠ 0 → (X w ∩ A).Nonempty) {Sx : Finset E} (hS : Sx ⊆ A)
    (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (hV : Vᵀ * V = 1) (hKd : sub K Sx = V * diagonal lam * Vᵀ)
    (hpos : 0 < 1 + q.avg (fun w => ((X w ∩ Sx).card : ℝ)) -
      q.avg (fun w => ((X w ∩ A).card : ℝ))) :
    ∃ j, 1 + q.avg (fun w => ((X w ∩ Sx).card : ℝ)) - q.avg (fun w => ((X w ∩ A).card : ℝ)) ≤
      lam j := by
  have hr := det_restrict h A
  have hsx : ∀ w, X w ∩ A ∩ Sx = X w ∩ Sx := by
    intro w
    rw [inter_assoc, inter_eq_right.mpr hS]
  have hpos' : 0 < 1 + q.avg (fun w => ((X w ∩ A ∩ Sx).card : ℝ)) -
      q.avg (fun w => ((X w ∩ A).card : ℝ)) := by
    simp only [hsx]; exact hpos
  obtain ⟨j, hj⟩ := top_spectral hr (restrict_psd hK A) hforce Sx V lam hV
    (by rw [sub_restrict K hS]; exact hKd) hpos'
  exact ⟨j, by simp only [hsx] at hj; exact hj⟩

section
variable {n : ℕ} {x : Vec (n+1)}

theorem countSet_mono {D D' : Finset (Edge (n+1))} (h : D ⊆ D') : countSet D ⊆ countSet D' := by
  intro a ha
  unfold countSet at ha ⊢
  rcases a with (a | a) | a
  · simp only [inl_mem_disjSum, lifted, mem_filter, mem_univ, true_and] at ha ⊢
    exact h ha
  · simp only [inl_mem_disjSum, inr_mem_disjSum, mem_filter, mem_univ, true_and] at ha ⊢
    exact h ha
  · simp only [inr_mem_disjSum, mem_filter, mem_univ, true_and] at ha ⊢
    exact h ha

/-- **The draft's `q₁ ≥ 1 + M − p` for `draws`**: for any determinantal kernel of `draws` that is
positive semidefinite, if every draw has an exit, then every orthogonal diagonalization of the
block of a designated set of exits has a trial at least `1 + M − exitMean`. -/
theorem draws_top (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))
    (hp : 0 < ν.probEvent (InducesTreeOn P))
    {K : Matrix ((Edge n ⊕ RootLabel n) ⊕ RootLabel n) ((Edge n ⊕ RootLabel n) ⊕ RootLabel n) ℝ}
    (hdet : Determinantal (Conditioned.draws P hx ν hp) drawSet K) (hK : K.PosSemidef)
    (hforce : ∀ w, (Conditioned.draws P hx ν hp).mass w ≠ 0 →
      0 < total (cutEdges (P.image Fin.castSucc)) w)
    {Sx : Finset ((Edge n ⊕ RootLabel n) ⊕ RootLabel n)}
    (hS : Sx ⊆ countSet (cutEdges (P.image Fin.castSucc)))
    (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (hV : Vᵀ * V = 1) (hKd : sub K Sx = V * diagonal lam * Vᵀ)
    (hpos : 0 < 1 + (Conditioned.draws P hx ν hp).avg (fun w => ((drawSet w ∩ Sx).card : ℝ)) -
      exitMean x ν P) :
    ∃ j, 1 + (Conditioned.draws P hx ν hp).avg (fun w => ((drawSet w ∩ Sx).card : ℝ)) -
      exitMean x ν P ≤ lam j := by
  have hA : (Conditioned.draws P hx ν hp).avg
      (fun w => ((drawSet w ∩ countSet (cutEdges (P.image Fin.castSucc))).card : ℝ)) =
      exitMean x ν P := by
    rw [← Conditioned.cut_total P hx ν hp]
    congr 1
    funext w
    rw [total_card]
  have hf : ∀ w, (Conditioned.draws P hx ν hp).mass w ≠ 0 →
      (drawSet w ∩ countSet (cutEdges (P.image Fin.castSucc))).Nonempty := by
    intro w hw
    rw [← card_pos, ← total_card]
    exact hforce w hw
  rw [← hA] at hpos ⊢
  exact top_exits hdet hK _ hf hS V lam hV hKd hpos

/-- `draws_top` with the forced exit discharged (`Single.total_pos`). -/
theorem draws_top_nonempty (P : Finset (Fin n)) (hP : P.Nonempty) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hp : 0 < ν.probEvent (InducesTreeOn P))
    {K : Matrix ((Edge n ⊕ RootLabel n) ⊕ RootLabel n) ((Edge n ⊕ RootLabel n) ⊕ RootLabel n) ℝ}
    (hdet : Determinantal (Conditioned.draws P hx ν hp) drawSet K) (hK : K.PosSemidef)
    {Sx : Finset ((Edge n ⊕ RootLabel n) ⊕ RootLabel n)}
    (hS : Sx ⊆ countSet (cutEdges (P.image Fin.castSucc)))
    (V : Matrix Sx Sx ℝ) (lam : Sx → ℝ) (hV : Vᵀ * V = 1) (hKd : sub K Sx = V * diagonal lam * Vᵀ)
    (hpos : 0 < 1 + (Conditioned.draws P hx ν hp).avg (fun w => ((drawSet w ∩ Sx).card : ℝ)) -
      exitMean x ν P) :
    ∃ j, 1 + (Conditioned.draws P hx ν hp).avg (fun w => ((drawSet w ∩ Sx).card : ℝ)) -
      exitMean x ν P ≤ lam j :=
  draws_top P hx ν hp hdet hK (fun w _ => Single.total_pos hP w) hS V lam hV hKd hpos

end

end Reservations.Exterior.Spectral
