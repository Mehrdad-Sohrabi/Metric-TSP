import Reservations.TripleCover

/-!
# Covering triples: the third subgraph needs only an odd-free set of marks

A sharper form of the reduction in `TripleCover`. Take the first chord list to
be all chords: in graph terms the even subgraph `C₁` containing every chord of
the basis tree. Take for the second any vector `u` with inner product one with
every nonzero tree row: an even subgraph `C₂` containing every non-bridge tree
edge. These two already detect every nonzero ordinary row. A group is left
*open* when neither detects its mark (both members lie in `C₁` and in `C₂`).
The third chord list only has to detect the marks of the open groups, and by the
Fredholm alternative over `𝔽₂` (`exists_hit_odd`) one vector does so as soon as
every vanishing sum of open marks has an even number of terms
(`Physical.triple_of_odd`). In graph terms: no odd set of open groups forms a
cut. Marks equal to an ordinary row, or to another mark, need no separate
treatment here.
-/

noncomputable section
namespace Reservations.Cover.CycleTree
open Finset
open scoped Classical

/-- The Fredholm alternative over `𝔽₂`: if every vanishing combination of a
finite family has coefficient sum zero, one vector has inner product one with
every member of the family. -/
theorem exists_hit_odd {ι J : Type} [Fintype ι] [Fintype J] (v : ι → (J → F))
    (h : ∀ c : ι → F, ∑ i, c i • v i = 0 → ∑ i, c i = 0) :
    ∃ u : J → F, ∀ i, ∑ j, u j * v i j = 1 := by
  let φ : (ι → F) →ₗ[F] (J → F) := Fintype.linearCombination F v
  let σ : (ι → F) →ₗ[F] F := Fintype.linearCombination F (fun _ => (1:F))
  have hφ : ∀ c, φ c = ∑ i, c i • v i := fun c => Fintype.linearCombination_apply F v c
  have hσ : ∀ c, σ c = ∑ i, c i := fun c => by
    simp [σ, Fintype.linearCombination_apply]
  have hker : LinearMap.ker φ ≤ LinearMap.ker σ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [hσ]
    exact h c (by rw [← hφ]; exact hc)
  let f : LinearMap.range φ →ₗ[F] F :=
    ((LinearMap.ker φ).liftQ σ hker).comp (φ.quotKerEquivRange.symm : _ →ₗ[F] _)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  have key : ∀ i, g (v i) = 1 := by
    intro i
    let e : ι → F := fun k => if k = i then 1 else 0
    have he : φ e = v i := by
      rw [hφ]
      simp [e, ite_smul]
    have hmem : φ e ∈ LinearMap.range φ := ⟨e, rfl⟩
    have h1 : g (φ e) = f ⟨φ e, hmem⟩ := by
      rw [← hg]
      rfl
    rw [← he, h1]
    change (LinearMap.ker φ).liftQ σ hker (φ.quotKerEquivRange.symm ⟨φ e, hmem⟩) = 1
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply, hσ]
    simp [e]
  refine ⟨fun j => g (fun k => if j = k then 1 else 0), fun i => ?_⟩
  have expand := LinearMap.pi_apply_eq_sum_univ g (v i)
  calc ∑ j, (g fun k => if j = k then 1 else 0) * v i j
      = ∑ j, v i j • g (fun k => if j = k then 1 else 0) := by
        refine sum_congr rfl fun j _ => ?_
        rw [smul_eq_mul, mul_comm]
    _ = g (v i) := expand.symm
    _ = 1 := key i

namespace Physical
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)

/-- A group is left open by the all-chords list and a second vector `u` when
neither detects its mark. -/
def Open [Fintype I] [Fintype E] (s : Sides (I := I) (n := n)) (u : A.Chord → F) (i : I) : Prop :=
  ∑ j, (A.rows s).mark i j = 0 ∧ ∑ j, u j * (A.rows s).mark i j = 0

/-- A covering triple from a second vector that detects every nonzero tree row,
when the marks of the groups it leaves open have no vanishing sum with an odd
number of terms. -/
theorem triple_of_odd [Fintype I] [Fintype E] {s : Sides (I := I) (n := n)}
    (u : A.Chord → F) (hu : ∀ v ∈ A.treeRows s, ∑ j, u j * v j = 1)
    (odd : ∀ c : {i // A.Open s u i} → F,
      ∑ i, c i • (A.rows s).mark i.val = 0 → ∑ i, c i = 0) :
    A.Triple s := by
  obtain ⟨w, hw⟩ := exists_hit_odd (fun i : {i // A.Open s u i} => (A.rows s).mark i.val) odd
  refine ⟨![support (fun _ => (1:F)), support u, support w], fun row hne hrow => ?_⟩
  rcases hrow with hord | ⟨i, rfl⟩
  · rcases A.ordinary_cover s hne hord with ⟨j, rfl⟩ | htree
    · refine ⟨0, ?_⟩
      show mask column (support (fun _ => (1:F))) (A.unit j) = true
      rw [mask_support]
      simp [unit]
      rfl
    · refine ⟨1, ?_⟩
      show mask column (support u) row = true
      rw [mask_support, hu row htree]
      rfl
  · by_cases h1 : ∑ j, (A.rows s).mark i j = 0
    · by_cases h2 : ∑ j, u j * (A.rows s).mark i j = 0
      · refine ⟨2, ?_⟩
        show mask column (support w) ((A.rows s).mark i) = true
        rw [mask_support, hw ⟨i, h1, h2⟩]
        rfl
      · refine ⟨1, ?_⟩
        show mask column (support u) ((A.rows s).mark i) = true
        rw [mask_support, one_of_ne _ h2]
        rfl
    · refine ⟨0, ?_⟩
      show mask column (support (fun _ => (1:F))) ((A.rows s).mark i) = true
      rw [mask_support]
      simp only [one_mul]
      rw [one_of_ne _ h1]
      rfl

/-- The existential form: some vector detecting every nonzero tree row leaves
open only groups whose marks have no odd vanishing sum. -/
def OddFree [Fintype I] [Fintype E] (s : Sides (I := I) (n := n)) : Prop :=
  ∃ u : A.Chord → F, (∀ v ∈ A.treeRows s, ∑ j, u j * v j = 1) ∧
    ∀ c : {i // A.Open s u i} → F, ∑ i, c i • (A.rows s).mark i.val = 0 → ∑ i, c i = 0

theorem triple_of_oddFree [Fintype I] [Fintype E] {s : Sides (I := I) (n := n)}
    (h : A.OddFree s) : A.Triple s := by
  obtain ⟨u, hu, odd⟩ := h
  exact A.triple_of_odd u hu odd

end Physical
end Reservations.Cover.CycleTree

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}

/-- On every purchased system some even subgraph containing the tree leaves open
no odd set of groups whose marks sum to zero. -/
def OddAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M)
    (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s →
    A.OddFree s

omit [Fintype P] [∀ p, Fintype (V p)] in
theorem OddAt.toTripleAt (h : D.OddAt c) : D.TripleAt c := by
  intro x take M m r s A feasible bound span size del cut
  exact A.triple_of_oddFree (h M m r s feasible bound span size del cut)

omit [Fintype P] [∀ p, Fintype (V p)] in
theorem OddAt.toProjAt (h : D.OddAt c) : D.ProjAt c :=
  TripleAt.toProjAt D (OddAt.toTripleAt D h)

end Reservations.Purchase.Offer.Diagram
