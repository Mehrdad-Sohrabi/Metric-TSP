import RecursiveTSP.GridRanks
import RecursiveTSP.Hierarchy

/-!
# A laminar hierarchy from the geometric grid

The hierarchy is extracted from actual connected components. A selected
pair need only consist of different lower cells in the same upper cell,
with the prescribed cut bounds. Siblinghood survives deletion of high
excess nodes and root contraction. The label price bound is automatic.
-/
noncomputable section

namespace RecursiveTSP.Price.Grid
open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}
variable {d : Grid c x} {i j : ℤ} {A B P X : Shore n} {r v w : Fin n}

def Cell (d : Grid c x) (i : ℤ) (A : Shore n) : Prop :=
  ∃ C : (edgeGraph (d.F i)).ConnectedComponent, A = compVerts C

theorem Cell.nonempty (h : d.Cell i A) : A.Nonempty := by
  obtain ⟨C,rfl⟩ := h
  exact compVerts_nonempty C

theorem Cell.reach (h : d.Cell i A) (hv : v ∈ A) (hw : w ∈ A) :
    (edgeGraph (d.F i)).Reachable v w := by
  obtain ⟨C,rfl⟩ := h
  exact SimpleGraph.ConnectedComponent.exact
    ((mem_compVerts.mp hv).trans (mem_compVerts.mp hw).symm)

theorem Cell.absorb (h : d.Cell i A) (hv : v ∈ A)
    (hw : (edgeGraph (d.F i)).Reachable v w) : w ∈ A := by
  obtain ⟨C,rfl⟩ := h
  exact mem_compVerts.mpr
    ((SimpleGraph.ConnectedComponent.sound hw).symm.trans (mem_compVerts.mp hv))

theorem Cell.mono (ha : d.Cell i A) (hb : d.Cell j B) (h : i ≤ j)
    (hv : v ∈ A) (hv' : v ∈ B) : A ⊆ B := by
  intro u hu
  exact hb.absorb hv' ((ha.reach hv hu).mono (edgeGraph_mono (d.F_mono h)))

theorem Cell.nested (ha : d.Cell i A) (hb : d.Cell j B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  by_cases h : Disjoint A B
  · exact Or.inr (Or.inr h)
  obtain ⟨u, hu, hv⟩ := not_disjoint_iff.mp h
  rcases le_total i j with hij | hji
  · exact Or.inl (ha.mono hb hij hu hv)
  · exact Or.inr (Or.inl (hb.mono ha hji hv hu))

theorem Cell.price (ha : d.Cell i A) (sep : Disjoint A B)
    {e : Sym2 (Fin n)} (he : e ∈ betweenEdges A B) : d.s i ≤ c e := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (mem_filter.mp he).2
  have huv : u ≠ v := by
    rintro rfl
    exact disjoint_left.mp sep hu hv
  have hE : s(u,v) ∈ edgeFinset n := mem_filter.mpr ⟨mem_univ _, mt Sym2.mk_isDiag_iff.mp huv⟩
  by_contra! hlt
  have ha' : (edgeGraph (d.F i)).Adj u v :=
    edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨hE, hlt⟩, huv⟩
  exact disjoint_left.mp sep (ha.absorb hu ha'.reachable) hv

def retained (d : Grid c x) (r : Fin n) (A : Shore n) : Prop :=
  r ∉ A ∧ (A = ({r} : Shore n)ᶜ ∨ (∃ v, A = {v}) ∨ (∃ i, d.Cell i A ∧ cutSum x A ≤ 2.003))

private theorem le_top (h : r ∉ A) : A ⊆ ({r} : Shore n)ᶜ := by
  intro v hv
  rw [mem_compl, mem_singleton]
  exact fun he => h (he ▸ hv)

theorem retained_nested (ha : d.retained r A) (hb : d.retained r B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  by_cases hd : Disjoint A B
  · exact Or.inr (Or.inr hd)
  obtain ⟨v, hv, hw⟩ := not_disjoint_iff.mp hd
  rcases ha.2 with h | ⟨u, h⟩ | ⟨i, hi, -⟩
  · exact Or.inr (Or.inl (h.symm ▸ le_top hb.1))
  · subst A
    rw [mem_singleton] at hv
    exact Or.inl (singleton_subset_iff.mpr (hv ▸ hw))
  rcases hb.2 with h | ⟨u,h⟩ | ⟨j,hj,-⟩
  · exact Or.inl (h.symm ▸ le_top ha.1)
  · subst B
    rw [mem_singleton] at hw
    exact Or.inr (Or.inl (singleton_subset_iff.mpr (hw ▸ hv)))
  exact hi.nested hj

def hierarchy (d : Grid c x) (r : Fin n) : LaminarTree n where
  nodes := univ.filter (d.retained r)
  nested := fun _ hA _ hB => retained_nested (mem_filter.mp hA).2 (mem_filter.mp hB).2

theorem mem_hierarchy : A ∈ (d.hierarchy r).nodes ↔ d.retained r A := by
  simp [hierarchy]

theorem top_mem : ({r} : Shore n)ᶜ ∈ (d.hierarchy r).nodes :=
  mem_hierarchy.mpr ⟨by simp, Or.inl rfl⟩

theorem singleton_mem (h : r ≠ v) : {v} ∈ (d.hierarchy r).nodes :=
  mem_hierarchy.mpr ⟨by simpa using h, Or.inr (Or.inl ⟨v, rfl⟩)⟩

theorem small_node (hx : x ∈ subtourLP n) (h : A ∈ (d.hierarchy r).nodes) :
    cutSum x A ≤ 2.003 := by
  rcases (mem_hierarchy.mp h).2 with h | ⟨v,h⟩ | ⟨_,_,h⟩
  · rw [h, cutSum_compl, hx.2.1 r]; norm_num
  · rw [h, hx.2.1 v]; norm_num
  · exact h

/-- Two selected children of a single merge. -/
structure Selected (d : Grid c x) (r : Fin n) (i : ℤ) (A B : Shore n) : Prop where
  left : d.Cell i A
  right : d.Cell i B
  merged : ∃ P, d.Cell (i+1) P ∧ A ⊆ P ∧ B ⊆ P
  cuts : Geometry.Marked x r A B

namespace Selected
theorem flip (h : d.Selected r i A B) : d.Selected r i B A := by
  obtain ⟨P,hp,ha,hb⟩ := h.merged
  exact ⟨h.right,h.left,⟨P,hp,hb,ha⟩,h.cuts.flip⟩

theorem node (h : d.Selected r i A B) : A ∈ (d.hierarchy r).nodes :=
  mem_hierarchy.mpr ⟨h.cuts.root₁, Or.inr (Or.inr ⟨i,h.left,h.cuts.bound₁⟩)⟩

theorem ancestor (h : d.Selected r i A B) (hX : X ∈ (d.hierarchy r).nodes) (ha : A ⊂ X) :
    B ⊆ X := by
  obtain ⟨v,hv⟩ := h.cuts.left
  rcases (mem_hierarchy.mp hX).2 with htop | ⟨u,hx⟩ | ⟨j,hj,-⟩
  · rw [htop]
    exact le_top h.cuts.root₂
  · have hvu := ha.1 hv
    rw [hx,mem_singleton] at hvu
    exact (ha.2 (hx.symm ▸ (singleton_subset_iff.mpr (hvu ▸ hv)))).elim
  · by_cases hji : j ≤ i
    · exact (ha.2 (hj.mono h.left hji (ha.1 hv) hv)).elim
    obtain ⟨P,hp,h1,h2⟩ := h.merged
    exact h2.trans (hp.mono hj (by omega) (h1 hv) (ha.1 hv))

theorem siblings (h : d.Selected r i A B) :
    ∃ P, (d.hierarchy r).Child A P ∧ (d.hierarchy r).Child B P := by
  let C := (d.hierarchy r).nodes.filter (fun X => A ⊆ X ∧ B ⊆ X)
  have hC : C.Nonempty := ⟨({r} : Shore n)ᶜ,mem_filter.mpr
    ⟨top_mem, le_top h.cuts.root₁, le_top h.cuts.root₂⟩⟩
  obtain ⟨P,hp,hmin⟩ := exists_min_image C card hC
  obtain ⟨hn,hA,hB⟩ := mem_filter.mp hp
  have hne : ¬ P ⊆ A := by
    obtain ⟨v,hv⟩ := h.cuts.right
    exact fun h' => disjoint_left.mp h.cuts.sep (h' (hB hv)) hv
  have hne' : ¬ P ⊆ B := by
    obtain ⟨v,hv⟩ := h.cuts.left
    exact fun h' => disjoint_left.mp h.cuts.sep hv (h' (hA hv))
  refine ⟨P,⟨h.node,hn,⟨hA,hne⟩,?_⟩,⟨h.flip.node,hn,⟨hB,hne'⟩,?_⟩⟩
  · intro X hX hsub hxp
    by_contra hneq
    have hb := h.ancestor hX (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩)
    exact not_lt.mpr (hmin X (mem_filter.mpr ⟨hX,hsub,hb⟩)) (card_lt_card hxp)
  · intro X hX hsub hxp
    by_contra hneq
    have ha := h.flip.ancestor hX (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hneq⟩)
    exact not_lt.mpr (hmin X (mem_filter.mpr ⟨hX,ha,hsub⟩)) (card_lt_card hxp)
end Selected

/-- Convert selected grid pairs directly to the marking used for the
near-integral part of the argument. -/
def marking (d : Grid c x) (r : Fin n) (family : Finset (Labels n)) (level : Labels n → ℤ)
    (chosen : ∀ h ∈ family, ∃ A B, d.Selected r (level h) A B ∧ h = betweenEdges A B) :
    Marking c x r where
  tree := d.hierarchy r
  family := family
  floor := fun h => d.s (level h)
  floor_nn := fun _ _ => (d.positive _).le
  price := by
    intro h hh e he _
    obtain ⟨A,B,hs,heq⟩ := chosen h hh
    exact hs.left.price hs.cuts.sep (heq ▸ he)
  sibling := by
    intro h hh
    obtain ⟨A,B,hs,heq⟩ := chosen h hh
    obtain ⟨P,ha,hb⟩ := hs.siblings
    exact ⟨A,B,P,ha,hb,hs.cuts,heq⟩

end RecursiveTSP.Price.Grid
