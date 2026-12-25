import Reservations.TDI
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Optimal vertices of the covering LP

For a feasible nonnegative covering system with binary coefficients and
demands at most two, every nonnegative linear objective attains a minimum.
First minimize the objective, then total multiplicity, then the coordinates
in any prescribed order. This gives exactly one extreme point of the
original, possibly unbounded feasible set, with each multiplicity at most two.

The dual proof below uses finite-dimensional separation. Uncrossing onto
totally unimodular supports then gives an integral optimum. The single-level
application verifies that condition. Algorithmic running time is separate.
-/

noncomputable section
namespace Reservations.Optimal
open Finset Matrix

variable {I J : Type}

/-- The full face of minimizers. No boundedness is implicit. -/
def minima (S : Set (J → ℝ)) (g : (J → ℝ) → ℝ) : Set (J → ℝ) :=
  {x | x ∈ S ∧ ∀ y ∈ S, g x ≤ g y}

theorem minima_subset (S : Set (J → ℝ)) (g : (J → ℝ) → ℝ) :
    minima S g ⊆ S := fun _ hx => hx.1

theorem minima_closed {S : Set (J → ℝ)} {g : (J → ℝ) → ℝ}
    (hs : IsClosed S) (hg : Continuous g) : IsClosed (minima S g) := by
  have he : minima S g = S ∩ ⋂ y ∈ S, {x | g x ≤ g y} := by
    ext x
    simp [minima]
  rw [he]
  exact hs.inter (isClosed_iInter (fun _ => isClosed_iInter
    (fun _ => isClosed_le hg continuous_const)))

theorem minima_compact {S : Set (J → ℝ)} {g : (J → ℝ) → ℝ}
    (hs : IsCompact S) (hg : Continuous g) : IsCompact (minima S g) :=
  hs.of_isClosed_subset (minima_closed hs.isClosed hg) (minima_subset _ _)

theorem minima_nonempty {S : Set (J → ℝ)} {g : (J → ℝ) → ℝ}
    (hs : IsCompact S) (hn : S.Nonempty) (hg : Continuous g) :
    (minima S g).Nonempty := by
  obtain ⟨x, hx, hm⟩ := hs.exists_isMinOn hn hg.continuousOn
  exact ⟨x, hx, fun _ hy => hm hy⟩

theorem minima_extreme (S : Set (J → ℝ)) (g : (J → ℝ) → ℝ)
    (hg : ∀ a b : ℝ, ∀ x y : J → ℝ, g (a • x + b • y) = a*g x+b*g y) :
    IsExtreme ℝ S (minima S g) := by
  refine ⟨minima_subset _ _, ?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
  have him := hz.2 y hy
  have hzx : g x ≤ g z := by
    by_contra! h
    have hm : g z = a*g x+b*g y := by rw [← he, hg]
    have h₀ := mul_lt_mul_of_pos_left h ha
    have h₁ := mul_le_mul_of_nonneg_left him hb.le
    have h₂ : a*g z+b*g z = g z := by rw [← add_mul, hab, one_mul]
    linarith only [hm, h₀, h₁, h₂]
  exact ⟨hx, fun t ht => hzx.trans (hz.2 t ht)⟩

/-- Successive coordinate minimization, with earlier coordinates fixed. -/
def lexFace : List J → Set (J → ℝ) → Set (J → ℝ)
  | [], S => S
  | i :: is, S => lexFace is (minima S (fun x => x i))

theorem lex_extreme (order : List J) (S : Set (J → ℝ)) :
    IsExtreme ℝ S (lexFace order S) := by
  induction order generalizing S with
  | nil => exact IsExtreme.refl _ _
  | cons i order ih =>
    exact (minima_extreme S (fun x => x i) (by intros; rfl)).trans (ih _)

theorem lex_nonempty (order : List J) {S : Set (J → ℝ)}
    (hs : IsCompact S) (hn : S.Nonempty) : (lexFace order S).Nonempty := by
  induction order generalizing S with
  | nil => exact hn
  | cons i order ih =>
    exact ih (minima_compact hs (continuous_apply i))
      (minima_nonempty hs hn (continuous_apply i))

theorem lex_agreement (order : List J) {S : Set (J → ℝ)}
    {x y : J → ℝ} (hx : x ∈ lexFace order S) (hy : y ∈ lexFace order S) :
    ∀ i ∈ order, x i = y i := by
  induction order generalizing S with
  | nil => simp
  | cons i order ih =>
    rw [lexFace] at hx hy
    have hx' := (lex_extreme order (minima S (fun x => x i))).subset hx
    have hy' := (lex_extreme order (minima S (fun x => x i))).subset hy
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_antisymm (hx'.2 _ hy'.1) (hy'.2 _ hx'.1)
    · exact ih hx hy _ hj

/-- Any complete ordering, even with repetitions, selects a singleton
    extreme face of a nonempty compact set. -/
theorem lex_vertex (order : List J) (hall : ∀ i, i ∈ order)
    {S : Set (J → ℝ)} (hs : IsCompact S) (hn : S.Nonempty) :
    ∃ x ∈ S.extremePoints ℝ, lexFace order S = {x} := by
  obtain ⟨x,hx⟩ := lex_nonempty order hs hn
  have he : lexFace order S = {x} := by
    ext y
    constructor
    · intro hy
      exact Set.mem_singleton_iff.mpr (funext (fun i => lex_agreement order hy hx i (hall i)))
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hx
  exact ⟨x, isExtreme_singleton.mp (he ▸ lex_extreme order S), he⟩

variable [Fintype J]

/-- Nonnegative covering inequalities in the original ambient space. -/
def feasible (A : Matrix I J ℝ) (b : I → ℝ) : Set (J → ℝ) :=
  {x | 0 ≤ x ∧ b ≤ A *ᵥ x}

/-- The continuous linear price. -/
theorem price_continuous (c : J → ℝ) : Continuous (fun x => c ⬝ᵥ x) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

theorem price_extreme (S : Set (J → ℝ)) (c : J → ℝ) :
    IsExtreme ℝ S (minima S (fun x => c ⬝ᵥ x)) := by
  apply minima_extreme
  intro a b x y
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

theorem feasible_closed (A : Matrix I J ℝ) (b : I → ℝ) : IsClosed (feasible A b) := by
  have he : feasible A b =
      (Set.Ici (0 : J → ℝ)) ∩ ⋂ i, {x | b i ≤ A i ⬝ᵥ x} := by
    ext x
    simp only [feasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_Ici.inter
    (isClosed_iInter (fun i => isClosed_le continuous_const (price_continuous (A i))))

def clip (x : J → ℝ) : J → ℝ := fun j => min (x j) 2

omit [Fintype J] in
theorem clip_le (x : J → ℝ) : clip x ≤ x := fun _ => min_le_left _ _

omit [Fintype J] in
theorem clip_box {x : J → ℝ} (hx : 0 ≤ x) :
    clip x ∈ Set.Icc 0 (fun _ => 2) :=
  ⟨fun j => le_min (hx j) (by norm_num), fun _ => min_le_right _ _⟩

theorem clip_price (c x : J → ℝ) (hc : 0 ≤ c) : c ⬝ᵥ clip x ≤ c ⬝ᵥ x :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (clip_le x j) (hc j)

/-- If a row uses a clipped entry, that entry alone meets the whole demand.
    Otherwise the row is unchanged. -/
theorem clip_feasible {A : Matrix I J ℝ} {b : I → ℝ}
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (cap : ∀ i, b i ≤ 2) {x : J → ℝ} (hx : x ∈ feasible A b) :
    clip x ∈ feasible A b := by
  classical
  have hn := (clip_box hx.1).1
  refine ⟨hn, fun i => ?_⟩
  by_cases h : ∃ j, A i j = 1 ∧ 2 < x j
  · obtain ⟨j,hA,hj⟩ := h
    have hnonneg : ∀ k ∈ univ, 0 ≤ A i k * clip x k := by
      intro k _
      have hk : 0 ≤ A i k := by rcases binary i k with he | he <;> simp [he]
      exact mul_nonneg hk (hn k)
    have hj' : 2 = A i j * clip x j := by rw [hA, one_mul, clip, min_eq_right hj.le]
    exact (cap i).trans (hj'.le.trans (single_le_sum hnonneg (mem_univ j)))
  · have he : (A *ᵥ clip x) i = (A *ᵥ x) i := by
      apply sum_congr rfl
      intro j _
      change A i j * clip x j = A i j * x j
      rcases binary i j with hA | hA
      · rw [hA, zero_mul, zero_mul]
      · have hj : x j ≤ 2 := le_of_not_gt (fun hbad => h ⟨j,hA,hbad⟩)
        rw [clip, min_eq_left hj]
    rw [he]
    exact hx.2 i

/-- Compactness of the clipped box suffices even when the entire face of
    optimizers is unbounded. -/
theorem clipped_minima {S : Set (J → ℝ)} (hs : IsClosed S) (hn : S.Nonempty)
    (positive : ∀ x ∈ S, 0 ≤ x) (stable : ∀ x ∈ S, clip x ∈ S)
    {c : J → ℝ} (hc : 0 ≤ c) :
    (minima S (fun x => c ⬝ᵥ x)).Nonempty := by
  let K := S ∩ Set.Icc (0 : J → ℝ) (fun _ => 2)
  have hk : IsCompact K := isCompact_Icc.inter_left hs
  have hnk : K.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨clip x, stable x hx, clip_box (positive x hx)⟩
  obtain ⟨x,hx,hmin⟩ := minima_nonempty hk hnk (price_continuous c)
  exact ⟨x,hx.1, fun y hy => (hmin (clip y)
    ⟨stable y hy,clip_box (positive y hy)⟩).trans (clip_price c y hc)⟩

def best (S : Set (J → ℝ)) (c : J → ℝ) :=
  minima S (fun x => c ⬝ᵥ x)

def smallest (S : Set (J → ℝ)) (c : J → ℝ) :=
  best (best S c) (fun _ => 1)

theorem best_stable {S : Set (J → ℝ)} {c : J → ℝ} (hc : 0 ≤ c)
    (stable : ∀ x ∈ S, clip x ∈ S) (x : J → ℝ) (hx : x ∈ best S c) :
    clip x ∈ best S c :=
  ⟨stable x hx.1, fun y hy => (clip_price c x hc).trans (hx.2 y hy)⟩

theorem smallest_nonempty {S : Set (J → ℝ)} (hs : IsClosed S) (hn : S.Nonempty)
    (positive : ∀ x ∈ S, 0 ≤ x) (stable : ∀ x ∈ S, clip x ∈ S)
    {c : J → ℝ} (hc : 0 ≤ c) : (smallest S c).Nonempty :=
  clipped_minima (minima_closed hs (price_continuous c))
    (clipped_minima hs hn positive stable hc)
    (fun x hx => positive x hx.1) (best_stable hc stable)
    (show (0 : J → ℝ) ≤ fun _ => 1 from fun _ => zero_le_one)

/-- Any coordinate larger than two would strictly decrease the secondary
    objective after clipping. This holds even on zero-cost columns. -/
theorem smallest_bounded {S : Set (J → ℝ)} {c x : J → ℝ} (hc : 0 ≤ c)
    (stable : ∀ y ∈ S, clip y ∈ S) (hx : x ∈ smallest S c) :
    ∀ j, x j ≤ 2 := by
  have hle := hx.2 (clip x) (best_stable hc stable x hx.1)
  have hsum : ∑ j, x j ≤ ∑ j, clip x j := by simpa [dotProduct] using hle
  intro j
  by_contra! hbad
  have hlt : ∑ j, clip x j < ∑ j, x j :=
    sum_lt_sum (fun i _ => clip_le x i)
      ⟨j, mem_univ j, (min_le_right (x j) (2 : ℝ)).trans_lt hbad⟩
  exact (not_lt_of_ge hsum) hlt

theorem smallest_compact {S : Set (J → ℝ)} (hs : IsClosed S)
    (positive : ∀ x ∈ S, 0 ≤ x) (stable : ∀ x ∈ S, clip x ∈ S)
    {c : J → ℝ} (hc : 0 ≤ c) : IsCompact (smallest S c) := by
  have hsmall : IsClosed (smallest S c) :=
    minima_closed (minima_closed hs (price_continuous c)) (price_continuous (fun _ => 1))
  have hsubset : smallest S c ⊆ Set.Icc 0 (fun _ => 2) :=
    fun x hx => ⟨positive x hx.1.1, smallest_bounded hc stable hx⟩
  exact isCompact_Icc.of_isClosed_subset hsmall hsubset

theorem smallest_extreme (S : Set (J → ℝ)) (c : J → ℝ) :
    IsExtreme ℝ S (smallest S c) :=
  (price_extreme S c).trans (price_extreme (best S c) (fun _ => 1))

/-- Lexicographic tie-breaking realizes an extreme point of the original
    feasible set, after minimizing price and total multiplicity in that order.
    The coordinate order is an arbitrary list visiting every column. -/
theorem lex_optimal {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ}
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (cap : ∀ i, b i ≤ 2) (hc : 0 ≤ c) (hn : (feasible A b).Nonempty)
    (order : List J) (hall : ∀ j, j ∈ order) :
    ∃ x ∈ (feasible A b).extremePoints ℝ,
      (∀ y ∈ feasible A b, c ⬝ᵥ x ≤ c ⬝ᵥ y) ∧
      (∀ y ∈ feasible A b, c ⬝ᵥ y = c ⬝ᵥ x → ∑ j, x j ≤ ∑ j, y j) ∧
      (∀ j, 0 ≤ x j ∧ x j ≤ 2) ∧
      lexFace order (smallest (feasible A b) c) = {x} := by
  have hs := feasible_closed A b
  have positive : ∀ x ∈ feasible A b, 0 ≤ x := fun _ hx => hx.1
  have stable : ∀ x ∈ feasible A b, clip x ∈ feasible A b :=
    fun _ hx => clip_feasible binary cap hx
  have hsmall := smallest_compact hs positive stable hc
  have hne := smallest_nonempty hs hn positive stable hc
  obtain ⟨x,hx,he⟩ := lex_vertex order hall hsmall hne
  have hmem := (mem_extremePoints.mp hx).1
  have hext := (smallest_extreme (feasible A b) c).extremePoints_subset_extremePoints hx
  refine ⟨x,hext,hmem.1.2,?_,fun j => ⟨positive x hmem.1.1 j,
    smallest_bounded hc stable hmem j⟩,he⟩
  intro y hy hyc
  have hbest : y ∈ best (feasible A b) c :=
    ⟨hy, fun z hz => hyc.le.trans (hmem.1.2 z hz)⟩
  simpa [dotProduct] using hmem.2 y hbest

/-- Existence for the exact LP in the proof. The lower bound on row
    demands is unnecessary for the argument. -/
theorem optimal_extreme_point {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ}
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (cap : ∀ i, b i ≤ 2) (hc : 0 ≤ c) (hn : (feasible A b).Nonempty) :
    ∃ x ∈ (feasible A b).extremePoints ℝ,
      (∀ y ∈ feasible A b, c ⬝ᵥ x ≤ c ⬝ᵥ y) ∧ ∀ j, 0 ≤ x j ∧ x j ≤ 2 := by
  classical
  obtain ⟨x,hx,ho,_,hb,_⟩ :=
    lex_optimal binary cap hc hn univ.toList (fun j => mem_toList.mpr (mem_univ j))
  exact ⟨x,hx,ho,hb⟩

end Reservations.Optimal
end

noncomputable section
namespace Reservations.Optimal

open Finset Matrix
variable {I J : Type} [Fintype I] [Fintype J]

/-- A continuous functional on a finite product as a scalar product. -/
theorem represents (f : (J → ℝ) →L[ℝ] ℝ) :
    ∃ d : J → ℝ, ∀ y : J → ℝ, y ⬝ᵥ d = f y := by
  classical
  refine ⟨fun j => f (Pi.single j 1), fun y => ?_⟩
  have he : ∑ j, y j • (Pi.single j 1 : J → ℝ) = y := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = f (∑ j, y j • (Pi.single j 1 : J → ℝ)) := by
      simp [dotProduct, map_sum, map_smul]
    _ = f y := by rw [he]

/-- The row mass of a nonempty binary row is at least one. -/
theorem rowMass (u : J → ℝ) (h : ∀ j, u j = 0 ∨ u j = 1) :
    u = 0 ∨ 1 ≤ u ⬝ᵥ (fun _ => 1) := by
  classical
  by_cases hx : ∃ j, u j = 1
  · right
    obtain ⟨j,hj⟩ := hx
    have hn : ∀ k ∈ univ, 0 ≤ u k * (1 : ℝ) := by
      intro k _
      rcases h k with hk | hk <;> simp [hk]
    exact (show 1 ≤ u j * (1:ℝ) by simp [hj]).trans (single_le_sum hn (mem_univ j))
  · left
    funext j
    exact (h j).resolve_right (fun he => hx ⟨j,he⟩)

/-- A finite separating alternative for binary rows. A bounded box for
    the representing coefficients suffices because every nonzero row
    has mass at least one. -/
theorem binary_alternative (M : Matrix I J ℝ) (binary : ∀ i j, M i j = 0 ∨ M i j = 1)
    (c : J → ℝ) :
    (∃ z : I → ℝ, 0 ≤ z ∧ z ᵥ* M = c) ∨
      ∃ d : J → ℝ, 0 ≤ M *ᵥ d ∧ c ⬝ᵥ d < 0 := by
  classical
  let u := max 1 (c ⬝ᵥ (fun _ => 1))
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu' : c ⬝ᵥ (fun _ => 1) ≤ u := le_max_right _ _
  let B := Set.Icc (0 : I → ℝ) (fun _ => u)
  let K := M.vecMulLinear '' B
  by_cases h : c ∈ K
  · obtain ⟨z,hz,he⟩ := h
    exact .inl ⟨z,hz.1,he⟩
  right
  have hconv : Convex ℝ K := (convex_Icc _ _).linear_image M.vecMulLinear
  have hcomp : IsCompact K := isCompact_Icc.image M.vecMulLinear.continuous_of_finiteDimensional
  obtain ⟨g,a,hc,hs⟩ := geometric_hahn_banach_point_closed hconv hcomp.isClosed h
  have ha : a < 0 := by
    have hzero : (0 : J → ℝ) ∈ K :=
      ⟨0, ⟨le_rfl,fun _ => hu.le⟩,map_zero _⟩
    simpa using hs _ hzero
  obtain ⟨v,hv⟩ := represents g
  let d := u • v - a • (fun _ : J => (1:ℝ))
  have hd (y : J → ℝ) : y ⬝ᵥ d = u*g y - a*(y ⬝ᵥ (fun _ => 1)) := by
    rw [show d = _ from rfl, dotProduct_sub, dotProduct_smul, dotProduct_smul, hv,
      smul_eq_mul, smul_eq_mul]
  refine ⟨d, fun i => ?_, ?_⟩
  · change 0 ≤ M i ⬝ᵥ d
    rcases rowMass (M i) (binary i) with hz | hm
    · rw [hz,zero_dotProduct]
    have hk : u • M i ∈ K := by
      refine ⟨Pi.single i u, ?_, ?_⟩
      · constructor <;> intro j <;> simp [Pi.single_apply] <;> split <;> first | exact hu.le | exact le_rfl
      · change Pi.single i u ᵥ* M = _
        rw [single_vecMul]
        rfl
    have hi := hs _ hk
    rw [map_smul, smul_eq_mul] at hi
    have hneg := mul_le_mul_of_nonpos_left hm ha.le
    rw [hd]
    linarith only [hi,hneg]
  · rw [hd]
    have hlt := mul_lt_mul_of_pos_left hc hu
    have hle := mul_le_mul_of_nonpos_left hu' ha.le
    linarith only [hlt,hle]

/-- The active constraints forbid a strict descent direction at an optimum. -/
theorem no_descent {A : Matrix I J ℝ} {b : I → ℝ} {c x : J → ℝ}
    (h : TDI.minimizes (TDI.feasible A b) c x)
    (d : J → ℝ) (hd : 0 ≤ TDI.tight A b x *ᵥ d) :
    0 ≤ c ⬝ᵥ d := by
  let slack := fun i => (A *ᵥ x) i - b i
  let motion := fun i => min ((A *ᵥ d) i) 0
  have hs : ∀ i, 0 ≤ slack i := fun i => sub_nonneg.mpr (h.1 i)
  have hz : ∀ i, slack i = 0 → motion i = 0 := by
    intro i he
    have hi := hd i
    rw [TDI.tight_eval, ite_eq_left (sub_eq_zero.mp he)] at hi
    exact min_eq_right hi
  obtain ⟨t,ht,hbound⟩ := TDI.common_step slack motion hs hz
  have hy : x+t • d ∈ TDI.feasible A b := by
    intro i
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have h₁ : -((A *ᵥ d) i) ≤ |motion i| :=
      (neg_le_neg (min_le_left _ _)).trans (neg_le_abs _)
    have h₂ := mul_le_mul_of_nonneg_left h₁ ht.le
    have h₃ := hbound i
    unfold slack at h₃
    linarith only [h₂,h₃]
  have ho := h.2 _ hy
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at ho
  exact nonneg_of_mul_nonneg_right (by linarith only [ho] : 0 ≤ t * (c ⬝ᵥ d)) ht

/-- Strong duality for a binary inequality system at any attained minimum.
    Coordinates are unrestricted. Identity rows express nonnegativity. -/
theorem attained_dual {A : Matrix I J ℝ} {b : I → ℝ} {c x : J → ℝ}
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (h : TDI.minimizes (TDI.feasible A b) c x) :
    ∃ z : I → ℝ, 0 ≤ z ∧ z ᵥ* A = c ∧ z ⬝ᵥ b = c ⬝ᵥ x := by
  classical
  have hb : ∀ i j, TDI.tight A b x i j = 0 ∨ TDI.tight A b x i j = 1 := by
    intro i j
    simp only [TDI.tight, of_apply]
    split
    · exact binary i j
    · exact .inl rfl
  rcases binary_alternative (TDI.tight A b x) hb c with ⟨u,hu,he⟩ | ⟨d,hd,hlt⟩
  · let z := fun i => if (A *ᵥ x) i = b i then u i else 0
    have hn : 0 ≤ z := by
      intro i
      change 0 ≤ z i
      unfold z
      split
      · exact hu i
      · exact le_rfl
    have heq : z ᵥ* A = c := by
      rw [← he]
      funext j
      simp only [vecMul, dotProduct, TDI.tight, of_apply, z]
      apply sum_congr rfl
      intro i _
      split <;> simp
    refine ⟨z, hn, heq, ?_⟩
    rw [← heq, ← dotProduct_mulVec]
    apply sum_congr rfl
    intro i _
    by_cases hi : (A *ᵥ x) i = b i
    · rw [hi]
    · simp [z,hi]
  · exact (hlt.not_ge (no_descent h d hd)).elim

variable {A : Matrix I J ℝ} {b : I → ℝ} {c x : J → ℝ}

omit [Fintype I] [Fintype J] in
theorem binary_augmented [DecidableEq J]
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∀ i j, TDI.augmented A i j = 0 ∨ TDI.augmented A i j = 1 := by
  rintro (i | i) j
  · change (1 : Matrix J J ℝ) i j = 0 ∨ (1 : Matrix J J ℝ) i j = 1
    rw [Matrix.one_apply]
    split <;> simp
  · exact binary i j

/-- Nonnegativity rows become dual slack. The remaining rows form a
    packing with exactly the price of the optimal cover. -/
theorem cover_strong_duality
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (h : TDI.minimizes (TDI.cover A b) c x) :
    ∃ z ∈ TDI.packing A c, z ⬝ᵥ b = c ⬝ᵥ x := by
  classical
  rw [TDI.cover_eq] at h
  obtain ⟨u,hu,hcol,hval⟩ := attained_dual (binary_augmented binary) h
  let z : I → ℝ := u ∘ Sum.inr
  let s : J → ℝ := u ∘ Sum.inl
  have decomp : u = Sum.elim s z := by funext r; cases r <;> rfl
  rw [TDI.augmented, decomp, sumElim_vecMul_fromRows, vecMul_one] at hcol
  rw [TDI.rhs, decomp, sumElim_dotProduct_sumElim] at hval
  refine ⟨z, ⟨fun i => hu (.inr i),fun j => ?_⟩, ?_⟩
  · rw [← hcol, Pi.add_apply]
    exact le_add_of_nonneg_left (hu (.inl j))
  · simpa [dotProduct] using hval

/-- If uncrossing supplies the indicated TU packing support, every vertex
    of this binary cover is integral. -/
theorem covered_vertex
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hb : TDI.integral b) (hpos : ∀ i, 1 ≤ b i)
    (hp : TDI.Repack A b) (hx : x ∈ (TDI.cover A b).extremePoints ℝ) :
    TDI.integral x := by
  classical
  have hA : TDI.integralMatrix A := by
    intro i j
    rcases binary i j with h | h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
  have hv : TDI.integralValues (TDI.cover A b) := by
    intro d hd y hy
    obtain ⟨z,hz,he⟩ := cover_strong_duality binary hy
    exact TDI.value_of_repack hp hb hpos hd hy.1 hz he
  rw [TDI.cover_eq] at hv hx
  exact TDI.vertex_of_integralValues (TDI.augmented_integral hA) hv hx

/-- With unit or double demands and a TU repacking theorem, an optimizer
    chosen by the prescribed price, multiplicity and coordinate tie-breaks
    has only zero, one and two as multiplicities. -/
theorem optimal_integral_cover
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (demands : ∀ i, b i = 1 ∨ b i = 2)
    (hp : TDI.Repack A b) (hc : 0 ≤ c) (hn : (TDI.cover A b).Nonempty)
    (order : List J) (hall : ∀ j, j ∈ order) :
    ∃ x ∈ (TDI.cover A b).extremePoints ℝ,
      TDI.minimizes (TDI.cover A b) c x ∧ TDI.integral x ∧
      (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) ∧
      lexFace order (smallest (TDI.cover A b) c) = {x} ∧
      ∃ z ∈ TDI.packing A c, z ⬝ᵥ b = c ⬝ᵥ x := by
  have cap : ∀ i, b i ≤ 2 := by intro i; rcases demands i with h | h <;> norm_num [h]
  have hpos : ∀ i, 1 ≤ b i := by intro i; rcases demands i with h | h <;> norm_num [h]
  have hb : TDI.integral b := by
    intro i
    rcases demands i with h | h
    · exact ⟨1,by simpa using h⟩
    · exact ⟨2,by simpa using h⟩
  obtain ⟨x,hx,hopt,_,hbox,hface⟩ := lex_optimal binary cap hc hn order hall
  have hmin : TDI.minimizes (TDI.cover A b) c x := ⟨hx.1,hopt⟩
  have hi := covered_vertex binary hb hpos hp hx
  refine ⟨x,hx,hmin,hi,?_,hface,cover_strong_duality binary hmin⟩
  intro j
  obtain ⟨k,hk⟩ := hi j
  obtain ⟨hlo,hhi⟩ := hbox j
  rw [hk] at hlo hhi ⊢
  have lo : 0 ≤ k := by exact_mod_cast hlo
  have up : k ≤ 2 := by exact_mod_cast hhi
  interval_cases k <;> norm_num


omit [Fintype I] in
/-- A witness column for each row suffices for feasibility. -/
theorem feasible_of_witnesses
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) (cap : ∀ i, b i ≤ 2)
    (witness : ∀ i, ∃ j, A i j = 1) : (TDI.cover A b).Nonempty := by
  refine ⟨fun _ => 2, fun _ => by norm_num, fun i => ?_⟩
  obtain ⟨j,hj⟩ := witness i
  have hn : ∀ k ∈ univ, 0 ≤ A i k * (2:ℝ) := by
    intro k _
    rcases binary i k with h | h <;> norm_num [h]
  exact (cap i).trans ((show 2 ≤ A i j * (2:ℝ) by simp [hj]).trans
    (single_le_sum hn (mem_univ j)))

/-- For the comparison with the scaled subtour vector, only rows with
    positive packing weights need to hold. -/
theorem positive_rows_suffice {z : I → ℝ} {y : J → ℝ}
    (hz : z ∈ TDI.packing A c) (hy : 0 ≤ y)
    (paid : ∀ i, 0 < z i → b i ≤ (A *ᵥ y) i) :
    z ⬝ᵥ b ≤ c ⬝ᵥ y := by
  calc
    _ ≤ z ⬝ᵥ (A *ᵥ y) := by
      apply sum_le_sum
      intro i _
      rcases (hz.1 i).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (paid i h) h.le
    _ = (z ᵥ* A) ⬝ᵥ y := dotProduct_mulVec z A y
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hz.2 j) (hy j)

/-- Strong duality followed by uncrossing yields a price certificate
    supported on a TU restriction. Its entries need not be integral for
    real costs. Testing only the strictly positive rows suffices. -/
theorem price_certificate
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hp : TDI.Repack A b) (hx : TDI.minimizes (TDI.cover A b) c x) :
    ∃ S : Finset I, (A.submatrix (fun i : ↥S => i.val) id).IsTotallyUnimodular ∧
      ∃ w ∈ TDI.packing (A.submatrix (fun i : ↥S => i.val) id) c,
        w ⬝ᵥ (fun i => b i.val) = c ⬝ᵥ x ∧
        ∀ y : J → ℝ, 0 ≤ y →
          (∀ i : ↥S, 0 < w i → b i.val ≤ (A *ᵥ y) i.val) → c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  obtain ⟨z,hz,he⟩ := cover_strong_duality binary hx
  obtain ⟨S,htu,w,hw,hv⟩ := hp z hz.1
  let M := A.submatrix (fun i : ↥S => i.val) id
  let d := fun i : ↥S => b i.val
  have hw' : w ∈ TDI.packing M c := ⟨hw.1,fun j => (hw.2 j).trans (hz.2 j)⟩
  have hx' : x ∈ TDI.cover M d := ⟨hx.1.1,fun i => hx.1.2 i.val⟩
  have he' : w ⬝ᵥ d = c ⬝ᵥ x :=
    le_antisymm (TDI.weak_duality hx' hw') (he.symm.le.trans hv)
  exact ⟨S,htu,w,hw',he',fun y hy h => he'.symm.le.trans
    (positive_rows_suffice (A := M) (b := d) hw' hy h)⟩


section SingleLevel

open Reservations.Cover Reservations.Wall
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Exact single-node specialization. At this level the repacking hypothesis
    follows from the uncrossing and network-matrix theorems. One entering
    column per row suffices, even if the requested demand is two. -/
theorem single_level_optimal {adj : V → V → Prop}
    (conn : ∀ d e, Relation.ReflTransGen adj d e)
    (S : Finset (Test V)) (allTests : ∀ X, X ∈ S ↔ X.Valid adj)
    (arc : J → Option (V × Option V))
    (witness : ∀ i : ↥S, ∃ j, Test.coeff (arc j) i.val = 1)
    (hc : 0 ≤ c) :
    let M := entryMatrix S arc
    let d := fun i : ↥S => i.val.demand
    ∃ x ∈ (TDI.cover M d).extremePoints ℝ,
      TDI.minimizes (TDI.cover M d) c x ∧ TDI.integral x ∧
      (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) ∧
      ∃ z ∈ TDI.packing M c, z ⬝ᵥ d = c ⬝ᵥ x := by
  classical
  let M := entryMatrix S arc
  let d := fun i : ↥S => i.val.demand
  have hb : ∀ i j, M i j = 0 ∨ M i j = 1 := by
    intro i j
    change Test.coeff (arc j) i.val = 0 ∨ Test.coeff (arc j) i.val = 1
    cases arc j with
    | none => exact .inl rfl
    | some p =>
      rcases p with ⟨v, _ | e⟩ <;> simp only [Test.coeff] <;> split_ifs <;> simp
  have hd (i : ↥S) : d i = 1 ∨ d i = 2 := by
    have h : i.val.wallSize ≤ 1 := ((allTests _).mp i.property).2
    change 2 - (i.val.wallSize : ℝ) = 1 ∨ 2 - (i.val.wallSize : ℝ) = 2
    have hh : i.val.wallSize = 0 ∨ i.val.wallSize = 1 := by omega
    rcases hh with h₀ | h₁ <;> norm_num [*]
  have cap : ∀ i, d i ≤ 2 := by intro i; rcases hd i with h | h <;> norm_num [h]
  have hn := feasible_of_witnesses hb cap witness
  have hr := TDI.repack_tests conn S allTests arc
  obtain ⟨x,hx,hopt,hi,hc',_,hdual⟩ :=
    optimal_integral_cover hb hd hr hc hn univ.toList (fun j => mem_toList.mpr (mem_univ j))
  exact ⟨x,hx,hopt,hi,hc',hdual⟩

end SingleLevel

end Reservations.Optimal
#print axioms Reservations.Optimal.lex_optimal
#print axioms Reservations.Optimal.optimal_extreme_point
#print axioms Reservations.Optimal.attained_dual
#print axioms Reservations.Optimal.cover_strong_duality
#print axioms Reservations.Optimal.optimal_integral_cover
#print axioms Reservations.Optimal.price_certificate
#print axioms Reservations.Optimal.single_level_optimal
