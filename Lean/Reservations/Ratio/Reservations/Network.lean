import RecursiveTSP.Pricing
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Directed paths in an oriented tree

A directed path column is the sum of the unit vectors of its edges.
Multiplying by the reduced incidence matrix telescopes the path to a pair
of endpoints. Completing a square minor with identity columns proves
total unimodularity. The incidence determinant argument uses the same
Laplace expansion principle as TSPGap.Incidence in Troy Lee's development.
-/

noncomputable section
namespace Reservations.Network
open Matrix Finset

variable {R C D E : Type}

def Small (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = -1

theorem Small.mul {x y : ℝ} (h : Small x) (g : Small y) : Small (x*y) := by
  rcases h with rfl | rfl | rfl <;> rcases g with rfl | rfl | rfl <;> norm_num [Small]

theorem Small.in_range {x : ℝ} (h : Small x) : x ∈ Set.range SignType.cast := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨-1, rfl⟩

theorem sign_power (k : ℕ) : Small ((-1)^k) := by
  induction k with
  | zero => simp [Small]
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul (.inr (.inr rfl))

/-- Columns have entries zero or a sign, with any two nonzero entries
necessarily opposite. Thus there are at most two nonzeros. -/
structure Signed (A : Matrix R C ℝ) : Prop where
  small : ∀ i j, Small (A i j)
  opposite : ∀ i k j, i ≠ k → A i j ≠ 0 → A k j ≠ 0 → A i j + A k j = 0

theorem Signed.restrict {A : Matrix R C ℝ} (h : Signed A)
    (f : D → R) (g : E → C) (hf : Function.Injective f) : Signed (A.submatrix f g) :=
  ⟨fun _ _ => h.small _ _, fun _ _ _ hi => h.opposite _ _ _ (fun e => hi (hf e))⟩

theorem Signed.two_sum [Fintype R] {A : Matrix R C ℝ} (h : Signed A)
    {i k : R} {j : C} (hne : i ≠ k) (hi : A i j ≠ 0) (hk : A k j ≠ 0) :
    ∑ u, A u j = 0 := by
  classical
  have hik := h.opposite i k j hne hi hk
  rw [← add_sum_erase _ _ (mem_univ i), sum_eq_single k]
  · exact hik
  · intro u hu huk
    have hui := (mem_erase.mp hu).1
    by_contra hne'
    have h₁ := h.opposite u k j huk hne' hk
    have h₂ := h.opposite u i j hui hne' hi
    exact hi (by linarith only [hik, h₁, h₂])
  · intro hn
    exact (hn (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)).elim

theorem signed_det_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : Signed A) : Small A.det := by
  classical
  induction n with
  | zero => simp [Small]
  | succ n ih =>
    by_cases sparse : ∃ j i, ∀ k, k ≠ i → A k j = 0
    · obtain ⟨j, i, hi⟩ := sparse
      rw [det_succ_column A j, sum_eq_single i]
      · exact ((sign_power _).mul (h.small i j)).mul
          (ih _ (h.restrict _ _ Fin.succAbove_right_injective))
      · intro k _ hk
        rw [hi k hk, mul_zero, zero_mul]
      · exact fun hn => (hn (mem_univ _)).elim
    · push Not at sparse
      have h0 : (fun _ => (1 : ℝ)) ᵥ* A = 0 := by
        funext j
        obtain ⟨i, _, hi⟩ := sparse j 0
        obtain ⟨k, hk, hk'⟩ := sparse j i
        simpa [vecMul, dotProduct] using h.two_sum hk.symm hi hk'
      refine .inl (Matrix.exists_vecMul_eq_zero_iff.mp ⟨_, ?_, h0⟩)
      intro he
      have h1 := congrFun he 0
      norm_num at h1

theorem Signed.det_small [Fintype R] [DecidableEq R] {A : Matrix R R ℝ}
    (h : Signed A) : Small A.det := by
  let e := (Fintype.equivFin R).symm
  rw [← det_submatrix_equiv_self e A]
  exact signed_det_fin _ (h.restrict e e e.injective)

theorem Signed.tu {A : Matrix R C ℝ} (h : Signed A) : A.IsTotallyUnimodular := by
  intro n f g hf _
  exact ((h.restrict f g hf).det_small).in_range

theorem Signed.append {A : Matrix R C ℝ} {B : Matrix R D ℝ}
    (a : Signed A) (b : Signed B) : Signed (fromCols A B) := by
  constructor
  · rintro i (j | j)
    · exact a.small i j
    · exact b.small i j
  · rintro i k (j | j)
    · exact a.opposite i k j
    · exact b.opposite i k j

/-- Algebraic form of the network matrix theorem. No inverse is computed.
The rows of an arbitrary minor are complemented with identity columns. -/
theorem network_tu [Fintype R] [DecidableEq R] (A : Matrix R R ℝ) (M : Matrix R C ℝ)
    (hn : A.det ≠ 0) (ha : Signed A) (hb : Signed (A*M)) : M.IsTotallyUnimodular := by
  classical
  intro k f g hf _
  let L := {i : R // i ∉ Set.range f}
  let v : L → R := Subtype.val
  let e : Fin k ⊕ L ≃ R :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl L)).trans
      (Equiv.sumCompl (fun i => i ∈ Set.range f))
  have el : ∀ i, e (.inl i) = f i := fun _ => rfl
  have er : ∀ i, e (.inr i) = v i := fun _ => rfl
  have diff : ∀ i j, f i ≠ v j := by
    intro i j he
    exact j.property ⟨i, he⟩
  let Z := fromCols (M.submatrix id g) ((1 : Matrix R R ℝ).submatrix id v)
  have htri : Z.submatrix e id =
      fromBlocks (M.submatrix f g) 0 (M.submatrix v g) 1 := by
    ext (i | i) (j | j)
    · simp [Z, el]
    · simp [Z, el, diff]
    · simp [Z, er]
    · by_cases hij : i = j
      · subst j
        simp [Z, er, Matrix.one_apply]
      · have hne : v i ≠ v j := fun h => hij (Subtype.ext h)
        simp [Z, er, hij, hne]
  have hprod : A * Z = fromCols ((A*M).submatrix id g) (A.submatrix id v) := by
    ext i (j | j)
    · simp [Z, Matrix.mul_apply]
    · simp [Z, Matrix.mul_apply, Matrix.one_apply]
  have hs : Signed (A * Z) := by
    rw [hprod]
    exact (hb.restrict id g Function.injective_id).append
      (ha.restrict id v Function.injective_id)
  have hsm := (hs.restrict e id e.injective).det_small
  rw [← submatrix_mul_equiv A Z e e id, det_mul, det_submatrix_equiv_self, htri,
    det_fromBlocks_zero₁₂, det_one, mul_one] at hsm
  apply Small.in_range
  rcases ha.det_small with h0 | h1 | h1
  · exact (hn h0).elim
  · simpa only [h1, one_mul] using hsm
  · have ht := hsm.mul (show Small (-1) from .inr (.inr rfl))
    simpa only [h1, neg_one_mul, mul_neg_one, neg_neg] using ht

section DirectedPaths

variable [DecidableEq R]

/-- The exceptional vertex none is the deleted row in reduced incidence. -/
def unitAt (x : Option R) (i : R) : ℝ := if x = some i then 1 else 0

def incidence (a b : C → Option R) : Matrix R C ℝ :=
  Matrix.of fun i j => unitAt (a j) i - unitAt (b j) i

theorem incidence_signed (a b : C → Option R) : Signed (incidence a b) := by
  have endpt : ∀ i j, incidence a b i j ≠ 0 → a j = some i ∨ b j = some i := by
    intro i j h
    by_contra! hk
    simp [incidence, unitAt, hk.1, hk.2] at h
  constructor
  · intro i j
    simp only [incidence, of_apply, unitAt]
    split_ifs <;> norm_num [Small]
  · intro i k j hne hi hk
    rcases endpt i j hi with hui | hvi <;> rcases endpt k j hk with huk | hvk
    · exact (hne (Option.some.inj (hui.symm.trans huk))).elim
    · simp [incidence, unitAt, hui, hvk, hne, hne.symm]
    · simp [incidence, unitAt, hvi, huk, hne, hne.symm]
    · exact (hne (Option.some.inj (hvi.symm.trans hvk))).elim

/-- Traversing a tree edge in either direction is permitted for the
connectivity check. -/
def Undirected (a b : R → Option R) (x y : Option R) : Prop :=
  ∃ j, (a j = x ∧ b j = y) ∨ (a j = y ∧ b j = x)

variable [Fintype R]

theorem tree_nonsingular (a b : R → Option R)
    (connected : ∀ i, Relation.ReflTransGen (Undirected a b) none (some i)) :
    (incidence a b).det ≠ 0 := by
  intro hz
  obtain ⟨v, hv, hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  let φ (x : Option R) := ∑ i, v i * unitAt x i
  have ht : ∀ j, φ (a j) = φ (b j) := by
    intro j
    have h := congrFun hker j
    simp only [vecMul, dotProduct, incidence, of_apply, mul_sub, sum_sub_distrib,
      Pi.zero_apply, sub_eq_zero] at h
    exact h
  have const : ∀ x, Relation.ReflTransGen (Undirected a b) none x → φ x = φ none := by
    intro x path
    induction path with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · exact (ht j).symm.trans ih
      · exact (ht j).trans ih
  apply hv
  funext i
  simpa [φ, unitAt] using const (some i) (connected i)

/-- Edge sequence of a directed path in the oriented tree. -/
inductive Path (a b : R → Option R) : Option R → List R → Option R → Prop where
  | nil (x) : Path a b x [] x
  | cons (i : R) {l y} (rest : Path a b (b i) l y) : Path a b (a i) (i :: l) y

theorem telescope {a b : R → Option R} {u v : Option R} {l : List R}
    (h : Path a b u l v) (i : R) :
    ∑ j, incidence a b i j * (l.count j : ℝ) = unitAt u i - unitAt v i := by
  induction h with
  | nil => simp
  | @cons j l y _ ih =>
    simp only [List.count_cons, Nat.cast_add, mul_add, sum_add_distrib, ih]
    simp [mul_ite, incidence]

def pathMatrix (path : C → List R) : Matrix R C ℝ :=
  Matrix.of fun i j => ((path j).count i : ℝ)

/-- Directed path incidence in any orientation of a tree is totally
unimodular. This also covers the empty columns. -/
theorem directed_paths_tu (a b : R → Option R)
    (connected : ∀ i, Relation.ReflTransGen (Undirected a b) none (some i))
    (path : C → List R) (start finish : C → Option R)
    (h : ∀ j, Path a b (start j) (path j) (finish j)) :
    (pathMatrix path).IsTotallyUnimodular := by
  have hm : incidence a b * pathMatrix path = incidence start finish := by
    ext i j
    rw [Matrix.mul_apply]
    exact telescope (h j) i
  refine network_tu _ _ (tree_nonsingular a b connected) (incidence_signed a b) ?_
  rw [hm]
  exact incidence_signed start finish

end DirectedPaths

section Integrality

variable [Fintype R] [DecidableEq R]

theorem integral_det (A : Matrix R R ℝ) (h : ∀ i j, ∃ z : ℤ, A i j = z) :
    ∃ z : ℤ, A.det = z := by
  choose b hb using h
  let B : Matrix R R ℤ := Matrix.of b
  have he : A = B.map (fun z => (z : ℝ)) := by
    ext i j
    exact hb i j
  exact ⟨B.det, by rw [he, Int.cast_det]⟩

/-- Cramer's rule for an arbitrary nonsingular square TU system. -/
theorem integral_solution (A : Matrix R R ℝ) (tu : A.IsTotallyUnimodular)
    (hn : A.det ≠ 0) (x : R → ℝ) (rhs : ∀ i, ∃ z : ℤ, (A *ᵥ x) i = z) :
    ∀ i, ∃ z : ℤ, x i = z := by
  have ha : ∀ i j, ∃ z : ℤ, A i j = z := by
    intro i j
    obtain ⟨s, hs⟩ := tu.apply i j
    refine ⟨(s : ℤ), ?_⟩
    rw [← hs]
    cases s <;> norm_num [SignType.cast]
  have hd := (isTotallyUnimodular_iff_fintype A).mp tu R id id
  rw [submatrix_id_id] at hd
  obtain ⟨s, hs⟩ := hd
  intro i
  obtain ⟨z, hz⟩ := integral_det (A.updateCol i (A *ᵥ x)) (by
    intro j k
    by_cases he : k = i
    · rw [he, updateCol_self]
      exact rhs j
    · rw [updateCol_ne he]
      exact ha j k)
  have col : A *ᵥ x = fun k => ∑ j, x j • A k j := by
    funext k
    simp [mulVec, dotProduct, mul_comm]
  rw [col, det_updateCol_sum, smul_eq_mul, ← hs] at hz
  cases s with
  | zero => exact (hn hs.symm).elim
  | neg =>
    refine ⟨-z, ?_⟩
    change x i * (-1) = (z : ℝ) at hz
    rw [Int.cast_neg]
    linarith only [hz]
  | pos =>
    refine ⟨z, ?_⟩
    change x i * 1 = (z : ℝ) at hz
    simpa using hz

/-- A basis of tight inequalities in the packing dual is integral. Rows
of the identity allow nonnegativity constraints to enter the basis. -/
theorem packing_basis_integral (M : Matrix R C ℝ) (tu : M.IsTotallyUnimodular)
    (active : R → R ⊕ C) (z : R → ℝ)
    (hn : ((fromRows 1 Mᵀ).submatrix active id).det ≠ 0)
    (tight : ∀ i, ∃ b : ℤ, (((fromRows 1 Mᵀ).submatrix active id) *ᵥ z) i = b) :
    ∀ i, ∃ b : ℤ, z i = b :=
  integral_solution _ ((IsTotallyUnimodular.one_fromRows _ tu.transpose).submatrix active id)
    hn z tight

end Integrality
end Reservations.Network
#print axioms Reservations.Network.directed_paths_tu
#print axioms Reservations.Network.packing_basis_integral
