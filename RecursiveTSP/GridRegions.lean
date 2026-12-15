import RecursiveTSP.GridHierarchy

/-! The full price hierarchy before filtering for the bundle certificate. -/
noncomputable section
namespace RecursiveTSP.Price.Grid

open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}
variable {d : Grid c x} {i j : ℤ} {A B P U : Shore n}

theorem Cell.separate (ha : d.Cell i A) (hb : d.Cell i B) (hne : A ≠ B) :
    Disjoint A B := by
  by_contra h
  obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp h
  exact hne (Subset.antisymm (ha.mono hb le_rfl hv hw) (hb.mono ha le_rfl hw hv))

def fullTree (d : Grid c x) : LaminarTree n where
  nodes := univ.filter (fun P => ∃ i, d.Cell i P)
  nested := by
    intro A hA B hB
    obtain ⟨i,hi⟩ := (mem_filter.mp hA).2
    obtain ⟨j,hj⟩ := (mem_filter.mp hB).2
    exact hi.nested hj

theorem mem_fullTree : P ∈ d.fullTree.nodes ↔ ∃ i, d.Cell i P := by
  simp [fullTree]

structure Region (d : Grid c x) where
  level : ℤ
  P : Shore n
  upper : d.Cell (level+1) P
  strict : ∃ U, d.Cell level U ∧ U ⊂ P

namespace Region
variable (R : Region d)

def children : Finset (Shore n) :=
  univ.filter (fun U => d.Cell R.level U ∧ U ⊆ R.P)
theorem mem_children : U ∈ R.children ↔ d.Cell R.level U ∧ U ⊆ R.P := by
  simp [children]

theorem not_lower (h : j ≤ R.level) : ¬ d.Cell j R.P := by
  intro hp
  obtain ⟨U,hu,hs⟩ := R.strict
  obtain ⟨v,hv⟩ := hu.nonempty
  exact hs.2 (hp.mono hu h (hs.1 hv) hv)

theorem P_injective : Function.Injective (Region.P (d := d)) := by
  intro R S h
  have he : R.level = S.level := by
    rcases lt_trichotomy R.level S.level with hlt | he | hgt
    · exact (S.not_lower (show R.level+1 ≤ S.level by omega) (h ▸ R.upper)).elim
    · exact he
    · exact (R.not_lower (show S.level+1 ≤ R.level by omega) (h.symm ▸ S.upper)).elim
  cases R
  cases S
  dsimp only at h he
  subst_vars
  rfl

theorem child (hu : d.Cell R.level U) (hs : U ⊆ R.P) : d.fullTree.Child U R.P := by
  have hne : U ≠ R.P := fun he => R.not_lower le_rfl (he ▸ hu)
  refine ⟨mem_fullTree.mpr ⟨_,hu⟩,mem_fullTree.mpr ⟨_,R.upper⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩,?_⟩
  intro X hX hux hxp
  obtain ⟨k,hk⟩ := mem_fullTree.mp hX
  obtain ⟨v,hv⟩ := hu.nonempty
  rcases le_or_gt k R.level with h | h
  · exact Subset.antisymm hux (hk.mono hu h (hux hv) hv)
  · exact (hxp.2 (R.upper.mono hk (by omega) (hs hv) (hux hv))).elim

theorem child_of_mem (h : U ∈ R.children) : d.fullTree.Child U R.P :=
  R.child (R.mem_children.mp h).1 (R.mem_children.mp h).2

theorem children_cover {v : Fin n} (hv : v ∈ R.P) : ∃ U ∈ R.children, v ∈ U := by
  let C := (edgeGraph (d.F R.level)).connectedComponentMk v
  have h : d.Cell R.level (compVerts C) := ⟨C,rfl⟩
  have hm : v ∈ compVerts C := mem_compVerts.mpr rfl
  exact ⟨_,R.mem_children.mpr ⟨h, h.mono R.upper (by omega) hm hv⟩,hm⟩

theorem children_disjoint {V : Shore n} (hu : U ∈ R.children) (hv : V ∈ R.children)
    (hne : U ≠ V) : Disjoint U V :=
  (R.mem_children.mp hu).1.separate (R.mem_children.mp hv).1 hne

theorem two_children : 2 ≤ R.children.card := by
  obtain ⟨U,hu,hs⟩ := R.strict
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp hs.2
  obtain ⟨V,hV,hvV⟩ := R.children_cover hv
  have ht : U ∈ R.children := R.mem_children.mpr ⟨hu,hs.1⟩
  exact one_lt_card.mpr ⟨U,ht,V,hV,fun he => hv' (he.symm ▸ hvV)⟩

theorem disjoint {R S : Region d} (h : R.level = S.level) (hne : R ≠ S) :
    Disjoint R.P S.P := by
  have hS : d.Cell (R.level+1) S.P := by rw [h]; exact S.upper
  exact R.upper.separate hS (fun he => hne (P_injective he))

theorem unique_child {R S : Region d} (hu : U ∈ R.children) (hv : U ∈ S.children) :
    R = S := by
  have ha := R.child_of_mem hu
  have hb := S.child_of_mem hv
  obtain ⟨v,hv'⟩ := (R.mem_children.mp hu).1.nonempty
  apply P_injective
  rcases d.fullTree.nested R.P ha.big S.P hb.big with h | h | h
  · by_contra hne
    exact ha.lt.2 ((hb.max _ ha.big ha.lt.1
      (Finset.ssubset_iff_subset_ne.mpr ⟨h,hne⟩)).symm.subset)
  · by_contra hne
    exact hb.lt.2 ((ha.max _ hb.big hb.lt.1
      (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hne⟩)).symm.subset)
  · exact (disjoint_left.mp h (ha.lt.1 hv') (hb.lt.1 hv')).elim

end Region
end RecursiveTSP.Price.Grid
