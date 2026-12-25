import RecursiveTSP.Determinantal
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# Diagonalizing the conditional boundary kernel

The kernel is a real positive semidefinite contraction. A void probability
of zero forces a unit eigenvalue. The construction below includes repeated
unit eigenvalues and arbitrary zero eigenvalues.
-/

noncomputable section
namespace RecursiveTSP.Exterior
open Finset Matrix TSPGap
open scoped Matrix

variable {I : Type*} [DecidableEq I] [Fintype I] {F : Finset I} {w : Finset I → ℝ}

def mask (F A : Finset I) : Matrix ↥F ↥F ℝ :=
  diagonal fun e => if e.val ∈ A then 0 else 1

structure Kernel (w : Finset I → ℝ) (F : Finset I) where
  K : Matrix ↥F ↥F ℝ
  pos : K.PosSemidef
  bounded : (1-K).PosSemidef
  void : ∀ A ⊆ F, weightMass w (fun T => T ∩ F ⊆ A) = (1 - K * mask F A).det

section Factor
variable {J : Type*} [DecidableEq J] [Fintype J]

private theorem factor {H : Matrix J J ℝ} (hp : H.PosSemidef) (hb : (1-H).PosSemidef) :
    ∃ (U : Matrix J J ℝ) (p : J → ℝ), Uᵀ * U = 1 ∧
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ H = U * diagonal p * Uᵀ := by
  let U : Matrix J J ℝ := hp.isHermitian.eigenvectorUnitary
  let p := hp.isHermitian.eigenvalues
  have hu : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_star_mul_self hp.isHermitian.eigenvectorUnitary)
  have he : H = U * diagonal p * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hp.isHermitian.spectral_theorem
  refine ⟨U,p,hu,fun i => ⟨hp.eigenvalues_nonneg i,?_⟩,he⟩
  have h := hb.conjTranspose_mul_mul_same U
  rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul,hu, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc,hu, Matrix.one_mul,
    Matrix.mul_assoc,hu,Matrix.mul_one] at h
  have hi := h.diag_nonneg (i := i)
  simpa using hi

omit [Fintype I] [DecidableEq J] [Fintype J] in
private theorem frame_sum (B : Matrix J ↥F ℝ) (a : I → J → ℝ)
    (ha : ∀ i : ↥F, ∀ j, a i.val j = B j i) (A : Finset I) :
    B * mask F A * Bᵀ = ∑ e ∈ F \ A, vecMulVec (a e) (a e) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply]
  have hdiff : F \ A = F.filter (fun e => e ∉ A) := by ext; simp
  rw [hdiff,sum_filter,sum_subtype F (fun _ => Iff.rfl)]
  refine sum_congr rfl fun e _ => ?_
  rw [mask,Matrix.mul_diagonal,Matrix.transpose_apply,vecMulVec_apply,ha,ha]
  by_cases he : e.val ∈ A <;> simp [he]

private theorem sqrt_factor {H U : Matrix J J ℝ} {p : J → ℝ}
    (hu : Uᵀ * U = 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (he : H = U * diagonal p * Uᵀ) :
    let B := diagonal (fun i => Real.sqrt (p i)) * Uᵀ
    Bᵀ * B = H ∧ B * Bᵀ = diagonal p := by
  dsimp only
  have hsq : diagonal (fun i => Real.sqrt (p i)) * diagonal (fun i => Real.sqrt (p i)) =
      diagonal p := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hp i).1)
  rw [transpose_mul,transpose_transpose,diagonal_transpose]
  constructor
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc U,hsq,he]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Uᵀ U,hu,Matrix.mul_one,hsq]

private theorem forced {H B : Matrix J J ℝ} {p : J → ℝ}
    (h₀ : (1-H).det = 0) (h₁ : Bᵀ * B = H) (h₂ : B * Bᵀ = diagonal p) :
    ∃ i, p i = 1 := by
  rw [← h₁, Matrix.det_one_sub_mul_comm, h₂,
    show 1 - diagonal p = diagonal (fun i => 1-p i) by
      ext i j; by_cases h : i = j <;> simp [h],
    Matrix.det_diagonal] at h₀
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp h₀
  exact ⟨i, by linarith⟩

private theorem order_forced (i : J) : ∃ k : ℕ, ∃ e : Fin (k+1) ≃ J, e 0 = i := by
  have hc : Fintype.card J = Fintype.card J - 1 + 1 := by
    have := Fintype.card_pos_iff.mpr (show Nonempty J from ⟨i⟩)
    omega
  let f := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨_,f.trans (Equiv.swap (f 0) i),by simp⟩

end Factor

namespace Kernel

theorem diagonalize (K : Kernel w F) (h₀ : weightMass w (fun T => T ∩ F ⊆ ∅) = 0) :
    Nonempty (DiagonalLaw w F) := by
  obtain ⟨U,p,hu,hp,he⟩ := factor K.pos K.bounded
  let B := diagonal (fun i => Real.sqrt (p i)) * Uᵀ
  have hb : Bᵀ * B = K.K ∧ B * Bᵀ = diagonal p := sqrt_factor hu hp he
  rw [K.void _ (empty_subset F),show mask F ∅ = 1 by simp [mask],Matrix.mul_one] at h₀
  obtain ⟨i,hi⟩ := forced h₀ hb.1 hb.2
  obtain ⟨k,e,h₀'⟩ := order_forced i
  have he₀ : p (e 0) = 1 := by rw [h₀',hi]
  let V (j : Fin (k+1)) (l : I) := if h : l ∈ F then U ⟨l,h⟩ (e j) else 0
  let q (j : Fin k) := p (e j.succ)
  let b (l : I) := column q (V 0) (fun j => V j.succ) l
  let Z := B.submatrix e id
  have hcol : ∀ l : ↥F, ∀ j, b l.val j = Z j l := by
    intro l j
    induction j using Fin.cases with
    | zero => simp [Z, B, b,column,V,l.property, Matrix.diagonal_mul,he₀]
    | succ j => simp [Z,B,b,column,V,q,l.property,Matrix.diagonal_mul]
  have horth (u v : Fin (k+1)) : (∑ l ∈ F, V u l * V v l) = if u = v then 1 else 0 := by
    have h := congrArg (fun X : Matrix ↥F ↥F ℝ => X (e u) (e v)) hu
    rw [sum_subtype (F := inferInstanceAs (Fintype ↥F)) F (fun _ => Iff.rfl)]
    simp only [V, dite_eq_left (Subtype.property _)]
    simpa [Matrix.mul_apply,Matrix.one_apply] using h
  have hz₁ : Zᵀ * Z = K.K := by
    unfold Z
    rw [transpose_submatrix, submatrix_mul_equiv, hb.1]
    rfl
  have hz₂ : Z * Zᵀ = (diagonal p).submatrix e e := by
    unfold Z
    rw [transpose_submatrix]
    change B.submatrix e (Equiv.refl ↥F) *
      Bᵀ.submatrix (Equiv.refl ↥F) e = _
    rw [submatrix_mul_equiv,hb.2]
  have hv : (∑ l ∈ F, vecMulVec (b l) (b l)) = (diagonal p).submatrix e e := by
    have h := frame_sum Z b hcol ∅
    rw [show mask F ∅ = 1 by simp [mask], Matrix.mul_one,sdiff_empty] at h
    exact h.symm.trans hz₂
  have frame : diagonal (Fin.cons (0:ℝ) (fun j => 1-q j)) +
      (∑ l ∈ F, vecMulVec (b l) (b l)) = 1 := by
    rw [hv]
    ext a c
    by_cases hac : a = c
    · subst c
      induction a using Fin.cases with
      | zero => simp [he₀]
      | succ j => simp [q]
    · simp [hac]
  refine ⟨⟨k,q,V 0,fun j => V j.succ,fun j => hp _,?_,?_,?_,frame,?_⟩⟩
  · unfold energy; simp_rw [pow_two]; simpa using horth 0 0
  · intro j; unfold energy; simp_rw [pow_two]; simpa using horth j.succ j.succ
  · intro j; simpa [(Fin.succ_ne_zero j).symm] using horth 0 j.succ
  · intro A hA
    rw [K.void A hA,← hz₁,Matrix.mul_assoc,Matrix.det_one_sub_mul_comm,frame_sum Z b hcol A]
    apply congrArg Matrix.det
    rw [← frame, add_sub_assoc,sub_eq_iff_eq_add.mpr ((sum_sdiff (f := fun l => vecMulVec (b l) (b l)) hA).symm.trans (add_comm _ _))]

omit [DecidableEq I] in
private theorem pos_projection (P : Matrix I I ℝ) (hP : Pᵀ = P) (h2 : P * P = P) :
    P.PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP,h2] at hp
  exact hp

private theorem restrict_det (P : Matrix I I ℝ) (F A : Finset I) :
    (1 - P * diagonal (fun e => if e ∈ F \ A then 1 else 0)).det =
    (1 - P.submatrix (Subtype.val : ↥F → I) Subtype.val * mask F A).det := by
  let L : Matrix I ↥F ℝ := P.submatrix id Subtype.val
  let R : Matrix ↥F I ℝ := Matrix.of fun i j =>
    if i.val = j then (if i.val ∈ A then 0 else 1) else 0
  have hL : L * R = P * diagonal (fun e => if e ∈ F \ A then 1 else 0) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_diagonal]
    by_cases hj : j ∈ F
    · let a : ↥F := ⟨j,hj⟩
      rw [sum_eq_single_of_mem a (mem_univ _)
        (fun b _ hb => by
          have hn : b.val ≠ j := fun he => hb (Subtype.ext he)
          simp [R,hn])]
      by_cases h : j ∈ A <;> simp [a,L,R,h,hj]
    · rw [sum_eq_zero (fun b _ => by
        have hn : b.val ≠ j := fun he => hj (he ▸ b.property)
        simp [R,hn])]
      simp [hj]
  have hR : R * L = mask F A * P.submatrix (Subtype.val : ↥F → I) Subtype.val := by
    ext i j
    rw [Matrix.mul_apply, mask,Matrix.diagonal_mul]
    rw [sum_eq_single_of_mem i.val (mem_univ _) (fun b _ hb => by simp [R,hb.symm])]
    simp [L,R]
  rw [← hL,Matrix.det_one_sub_mul_comm,hR,Matrix.det_one_sub_mul_comm]

/-- Restrict a projection process on the full ground set to a subfamily
of labels. The restricted matrix is a contraction, and its void events are
exactly those of the full process on the corresponding omitted labels. -/
def of_projection (w : Finset I → ℝ) (F : Finset I) (P : Matrix I I ℝ)
    (hP : Pᵀ = P) (h2 : P * P = P)
    (hv : ∀ B : Finset I, weightMass w (fun T => Disjoint T B) =
      (1 - P * Matrix.diagonal (fun e => if e ∈ B then 1 else 0)).det) : Kernel w F where
  K := P.submatrix Subtype.val Subtype.val
  pos := (pos_projection P hP h2).submatrix Subtype.val
  bounded := by
    have h₁ : (1-P)ᵀ = 1-P := by simp [hP]
    have h₂ : (1-P)*(1-P) = 1-P := by rw [Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,h2,sub_self,sub_zero]
    have he : (1-P).submatrix (Subtype.val : ↥F → I) (Subtype.val : ↥F → I) =
        1 - P.submatrix (Subtype.val : ↥F → I) (Subtype.val : ↥F → I) := by
      ext i j
      simp [Matrix.one_apply]
    rw [← he]
    exact (pos_projection (1-P) h₁ h₂).submatrix Subtype.val
  void := by
    intro A _
    rw [← restrict_det, ← hv]
    refine weightMass_congr fun T => ⟨fun hs => disjoint_left.mpr ?_,fun hd => ?_⟩
    · intro i hi hb
      exact (mem_sdiff.mp hb).2 (hs (mem_inter.mpr ⟨hi,(mem_sdiff.mp hb).1⟩))
    · intro i hi
      by_contra hn
      exact disjoint_left.mp hd (mem_inter.mp hi).1 (mem_sdiff.mpr ⟨(mem_inter.mp hi).2,hn⟩)

end Kernel

section Bridge
variable {n : ℕ} {x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
  {r : Fin n} {W : Finset (Fin n)} {L R D : Labels n}
  {h : Geometry.ExteriorData x r W L R D}

namespace Matched

theorem cannot_miss (μ : TreeDist n y) (h : Geometry.ExteriorData x r W L R D)
    (F : Labels n) :
    weightMass (avoidDist (connLaw μ W) (cutEdges W \ F)) (fun T => T ∩ F ⊆ ∅) = 0 := by
  rw [weightMass_avoidDist, connLaw,weightMass_faceDist,weightMass_face]
  suffices hz : weightMass μ.prob (fun G =>
      (G ∩ F ⊆ ∅ ∧ (G ∩ (cutEdges W \ F)).card = 0) ∧
      (G ∩ internalEdges W).card = W.card-1) = 0 by
    rw [hz,zero_div,zero_div]
  unfold weightMass
  refine sum_eq_zero fun G _ => ?_
  split
  · rename_i he
    by_contra hg
    obtain ⟨u,hu⟩ := h.nonempty
    obtain ⟨p⟩ := (μ.support_spanningTree G hg).2.2.preconnected u r
    obtain ⟨a,_,ha,hb⟩ := p.exists_boundary_dart {v | v ∈ W} hu h.root
    have he' : s(a.fst,a.snd) ∈ cutEdges W := mem_cutEdges_pair.mpr (Or.inl ⟨ha,hb⟩)
    have hg' : s(a.fst,a.snd) ∈ G := a.adj.1
    have hn : s(a.fst,a.snd) ∉ F :=
      fun hF => notMem_empty _ (he.1.1 (mem_inter.mpr ⟨hg',hF⟩))
    have hpos := card_pos.mpr
      (show (G ∩ (cutEdges W \ F)).Nonempty from
        ⟨_,mem_inter.mpr ⟨hg',mem_sdiff.mpr ⟨he',hn⟩⟩⟩)
    exact hpos.ne' he.1.2
  · rfl

/-- A determinantal kernel for each conditional law suffices. A tree
necessarily crosses W, forcing the distinguished unit eigenvalue. -/
theorem ofKernels (M : Matched μ h) (hx : x ∈ subtourLP n)
    (a : ∀ (S : Finset ↥(L \ D)) (T : Finset ↥(R \ D)), 0 < target (demand x S T) →
      Nonempty (Kernel (avoidDist (connLaw μ W) (omitLabels W S T))
        (original S ∪ original T))) : BoundaryLaw μ h := by
  apply M.ofDeterminants hx
  intro S T ht
  obtain ⟨K⟩ := a S T ht
  exact K.diagonalize (cannot_miss μ h _)

end Matched
end Bridge
end RecursiveTSP.Exterior
