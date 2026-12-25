import Reservations.Hierarchy

/-!
# A hierarchy of cells from a laminar family

The retained cells at a threshold form a laminar family of nonempty city
sets containing all cities and every singleton. Such a family gives a
`Hierarchy.Cells` on `Fin (n+1)`: its nodes are the members, ordered by
inclusion; the children of a member are its maximal proper members; the
locator returns the child containing a city. The last city, the twin of
the root, lies in no cell, as `Diagram.exterior` requires.
-/
noncomputable section
namespace Reservations.Laminar
open Finset
open scoped Classical

/-- A laminar family of nonempty sets of cities containing all cities and every
singleton. -/
structure Family (n : ℕ) where
  sets : Finset (Finset (Fin n))
  ne : ∀ s ∈ sets, s.Nonempty
  top : univ ∈ sets
  single : ∀ v, {v} ∈ sets
  laminar : ∀ s ∈ sets, ∀ t ∈ sets, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

namespace Family
variable {n : ℕ} (L : Family n)

/-- The members of the family, ordered by inclusion. -/
abbrev Node := {s : Finset (Fin n) // s ∈ L.sets}

/-- The maximal proper members of a member. -/
def children (p : L.Node) : Finset L.Node :=
  univ.filter fun q => q < p ∧ ∀ r : L.Node, q < r → ¬ r < p

/-- The children of a member, as a type. -/
abbrev Child (p : L.Node) := {q : L.Node // q ∈ L.children p}

theorem mem_children {p q : L.Node} :
    q ∈ L.children p ↔ q < p ∧ ∀ r : L.Node, q < r → ¬ r < p := by
  simp [children]

theorem lt_iff {p q : L.Node} : p < q ↔ p.val ⊂ q.val := Iff.rfl

theorem le_iff {p q : L.Node} : p ≤ q ↔ p.val ⊆ q.val := Iff.rfl

/-- Two children of one member are equal or disjoint. -/
theorem children_disjoint {p : L.Node} {d e : L.Node} (hd : d ∈ L.children p)
    (he : e ∈ L.children p) (ne : d ≠ e) : Disjoint d.val e.val := by
  rcases L.laminar _ d.2 _ e.2 with h|h|h
  · have lt : d < e := lt_of_le_of_ne h ne
    exact ((L.mem_children.mp hd).2 e lt (L.mem_children.mp he).1).elim
  · have lt : e < d := lt_of_le_of_ne h (Ne.symm ne)
    exact ((L.mem_children.mp he).2 d lt (L.mem_children.mp hd).1).elim
  · exact h

/-- Every member strictly below `p` lies in a child of `p`. -/
theorem below_child {p q : L.Node} (h : q < p) : ∃ d ∈ L.children p, q ≤ d := by
  classical
  let up := univ.filter fun r : L.Node => q ≤ r ∧ r < p
  have hne : up.Nonempty := ⟨q,mem_filter.mpr ⟨mem_univ _,le_rfl,h⟩⟩
  obtain ⟨d,hd,hmax⟩ := up.exists_max_image (fun r => r.val.card) hne
  obtain ⟨_,hqd,hdp⟩ := mem_filter.mp hd
  refine ⟨d,L.mem_children.mpr ⟨hdp,fun r hr hrp => ?_⟩,hqd⟩
  have := hmax r (mem_filter.mpr ⟨mem_univ _,hqd.trans hr.le,hrp⟩)
  exact absurd (card_lt_card hr) (not_lt.mpr this)

/-- A city of a non-singleton member lies in one of its children. -/
theorem point_child {p : L.Node} {v : Fin n} (hv : v ∈ p.val) (hs : p.val ≠ {v}) :
    ∃ d ∈ L.children p, v ∈ d.val := by
  let q : L.Node := ⟨{v},L.single v⟩
  have lt : q < p := by
    refine (L.lt_iff).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun e => hs e.symm⟩)
    intro w hw
    change w ∈ ({v} : Finset (Fin n)) at hw
    rw [mem_singleton.mp hw]
    exact hv
  obtain ⟨d,hd,hle⟩ := L.below_child lt
  exact ⟨d,hd,(L.le_iff.mp hle) (mem_singleton_self v)⟩

/-- The embedding of the cities into the cities with the twin. -/
def lift (s : Finset (Fin n)) : Finset (Fin (n+1)) := s.map Fin.castSuccEmb

theorem mem_lift {s : Finset (Fin n)} {x : Fin (n+1)} :
    x ∈ lift s ↔ ∃ v ∈ s, Fin.castSucc v = x := by
  simp [lift]

theorem last_not (s : Finset (Fin n)) : Fin.last n ∉ lift s := by
  rw [mem_lift]
  rintro ⟨v,_,h⟩
  exact (Fin.castSucc_lt_last v).ne h

theorem lift_sub {s t : Finset (Fin n)} : lift s ⊆ lift t ↔ s ⊆ t := by
  unfold lift
  exact map_subset_map

/-- The child of `p` containing a city, if any. -/
def locate (p : L.Node) (x : Fin (n+1)) : Option (L.Child p) :=
  if h : ∃ d : L.Child p, x ∈ lift d.val.val then some h.choose else none

theorem found (p : L.Node) (x : Fin (n+1)) (d : L.Child p) :
    L.locate p x = some d ↔ x ∈ lift d.val.val := by
  unfold locate
  constructor
  · intro h
    split at h
    · rename_i hx
      cases h
      exact hx.choose_spec
    · exact absurd h (by simp)
  · intro hx
    have ex : ∃ d : L.Child p, x ∈ lift d.val.val := ⟨d,hx⟩
    rw [dite_eq_left ex]
    congr 1
    by_contra ne
    have hc := ex.choose_spec
    have dis := L.children_disjoint ex.choose.2 d.2 (fun e => ne (Subtype.ext e))
    obtain ⟨v,hv,rfl⟩ := mem_lift.mp hc
    obtain ⟨w,hw,hw'⟩ := mem_lift.mp hx
    rw [Fin.castSucc_inj] at hw'
    subst hw'
    exact disjoint_left.mp dis hv hw

/-- The hierarchy of cells given by the family. -/
def cells : Hierarchy.Cells (Fin (n+1)) L.Child where
  node p := lift p.val
  child p d := d.val
  near p d := (L.mem_children.mp d.2).1
  maximal p d r hle hlt := by
    rcases hle.eq_or_lt with e|lt
    · exact e
    · exact ((L.mem_children.mp d.2).2 r lt hlt).elim
  branch p d := by
    obtain ⟨hlt,_⟩ := L.mem_children.mp d.2
    obtain ⟨v,hvp,hvd⟩ := exists_of_ssubset ((L.lt_iff).mp hlt)
    have hs : p.val ≠ {v} := by
      intro e
      obtain ⟨w,hw⟩ := L.ne _ d.val.2
      have := ((L.lt_iff).mp hlt).1 hw
      rw [e,mem_singleton] at this
      subst this
      exact hvd hw
    obtain ⟨e,he,hve⟩ := L.point_child hvp hs
    refine ⟨⟨e,he⟩,fun h => hvd ?_⟩
    have := congrArg (fun c : L.Child p => c.val.val) h
    simp only at this
    rw [← this]
    exact hve
  point p := by
    obtain ⟨v,hv⟩ := L.ne _ p.2
    exact ⟨Fin.castSucc v,mem_lift.mpr ⟨v,hv,rfl⟩⟩
  order p q := by
    rw [lift_sub]
    exact Iff.rfl
  chain p q h := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨hp,hq⟩ := mem_inter.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_lift.mp hp
    obtain ⟨w,hw,hw'⟩ := mem_lift.mp hq
    rw [Fin.castSucc_inj] at hw'
    subst hw'
    rcases L.laminar _ p.2 _ q.2 with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (disjoint_left.mp h hv hw).elim
  locate := L.locate
  found := L.found

theorem cells_node (p : L.Node) : L.cells.node p = lift p.val := rfl

theorem cells_exterior (x : Fin (n+1)) :
    x ∉ L.cells.node ⟨univ,L.top⟩ ↔ x = Fin.last n := by
  rw [cells_node]
  constructor
  · intro h
    by_contra ne
    apply h
    obtain ⟨v,rfl⟩ := Fin.exists_castSucc_eq.mpr ne
    exact mem_lift.mpr ⟨v,mem_univ _,rfl⟩
  · rintro rfl
    exact last_not _

/-- Every member other than the top is a child of some member: its least strict
upper bound. -/
theorem cells_above (p : L.Node) (hp : p ≠ ⟨univ,L.top⟩) :
    ∃ q d, L.cells.child q d = p := by
  let up := univ.filter fun r : L.Node => p < r
  have lt : p < ⟨univ,L.top⟩ := lt_of_le_of_ne (L.le_iff.mpr (subset_univ _)) hp
  have hne : up.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,lt⟩⟩
  obtain ⟨q,hq,hmin⟩ := up.exists_min_image (fun r => r.val.card) hne
  have hpq := (mem_filter.mp hq).2
  refine ⟨q,⟨p,L.mem_children.mpr ⟨hpq,fun r hr hrq => ?_⟩⟩,rfl⟩
  have := hmin r (mem_filter.mpr ⟨mem_univ _,hr⟩)
  exact absurd (card_lt_card hrq) (not_lt.mpr this)

/-- Every city lies in a child of every non-singleton member containing it. -/
theorem cells_partition (p : L.Node) (hp : Nonempty (L.Child p)) (x : Fin (n+1))
    (hx : x ∈ L.cells.node p) : ∃ d, L.cells.locate p x = some d := by
  obtain ⟨d⟩ := hp
  obtain ⟨v,hv,rfl⟩ := mem_lift.mp hx
  have hs : p.val ≠ {v} := by
    intro e
    obtain ⟨hlt,_⟩ := L.mem_children.mp d.2
    obtain ⟨w,hw⟩ := L.ne _ d.val.2
    have hw' := ((L.lt_iff).mp hlt).1 hw
    rw [e,mem_singleton] at hw'
    subst hw'
    have := ((L.lt_iff).mp hlt)
    rw [e] at this
    have sub : d.val.val = {w} := by
      apply Subset.antisymm this.1
      intro u hu
      rw [mem_singleton.mp hu]
      exact hw
    exact this.2 (sub ▸ Subset.rfl)
  obtain ⟨e,he,hve⟩ := L.point_child hv hs
  exact ⟨⟨e,he⟩,(L.found p _ ⟨e,he⟩).mpr (mem_lift.mpr ⟨v,hve,rfl⟩)⟩

/-- The least member containing a nonempty set of cities. -/
theorem exists_least (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ p : L.Node, S ⊆ p.val ∧ ∀ q : L.Node, S ⊆ q.val → p ≤ q := by
  let up := univ.filter fun q : L.Node => S ⊆ q.val
  have hne : up.Nonempty := ⟨⟨univ,L.top⟩,mem_filter.mpr ⟨mem_univ _,subset_univ _⟩⟩
  obtain ⟨p,hp,hmin⟩ := up.exists_min_image (fun q => q.val.card) hne
  have hSp := (mem_filter.mp hp).2
  refine ⟨p,hSp,fun q hq => ?_⟩
  obtain ⟨v,hv⟩ := hS
  rcases L.laminar _ p.2 _ q.2 with h|h|h
  · exact h
  · have := hmin q (mem_filter.mpr ⟨mem_univ _,hq⟩)
    have e : q.val = p.val := eq_of_subset_of_card_le h this
    exact (L.le_iff).mpr (e ▸ Subset.rfl)
  · exact (disjoint_left.mp h (hSp hv) (hq hv)).elim

/-- The least member containing a nonempty set. -/
def least (S : Finset (Fin n)) (hS : S.Nonempty) : L.Node := (L.exists_least S hS).choose

theorem least_spec (S : Finset (Fin n)) (hS : S.Nonempty) :
    S ⊆ (L.least S hS).val ∧ ∀ q : L.Node, S ⊆ q.val → L.least S hS ≤ q :=
  (L.exists_least S hS).choose_spec

/-- A child of the least member containing `A ∪ B` that meets `A` lies in `A`, provided `A` is
laminar with every member and every member strictly containing `A` contains `B`. -/
theorem child_inside {A B : Finset (Fin n)}
    (lamA : ∀ q : L.Node, q.val ⊆ A ∨ A ⊆ q.val ∨ Disjoint q.val A)
    (above : ∀ q : L.Node, A ⊂ q.val → B ⊆ q.val) (hAB : (A ∪ B).Nonempty)
    {d : L.Node} (hd : d ∈ L.children (L.least (A ∪ B) hAB)) (hmeet : (d.val ∩ A).Nonempty) :
    d.val ⊆ A := by
  obtain ⟨v,hv⟩ := hmeet
  obtain ⟨hvd,hvA⟩ := mem_inter.mp hv
  rcases lamA d with h|h|h
  · exact h
  · by_cases e : A = d.val
    · exact e ▸ Subset.rfl
    · have lt : A ⊂ d.val := Finset.ssubset_iff_subset_ne.mpr ⟨h,e⟩
      exfalso
      have hB := above d lt
      have hsub : A ∪ B ⊆ d.val := union_subset h hB
      have le := (L.least_spec (A ∪ B) hAB).2 d hsub
      exact (lt_irrefl _) (lt_of_le_of_lt le (L.mem_children.mp hd).1)
  · exact (disjoint_left.mp h hvd hvA).elim

/-- A city of the least member containing `A ∪ B` lies in one of its children, when that member
has another city. -/
theorem least_child {S : Finset (Fin n)} (hS : S.Nonempty) {u w : Fin n} (hu : u ∈ S)
    (hw : w ∈ S) (ne : u ≠ w) : ∃ e ∈ L.children (L.least S hS), u ∈ e.val := by
  have sub := (L.least_spec S hS).1
  refine L.point_child (sub hu) fun h => ne ?_
  have := sub hw
  rw [h,mem_singleton] at this
  exact this.symm

/-- With at least two cities the top member has a child. -/
theorem cells_rootChild (hn : 2 ≤ n) : Nonempty (L.Child ⟨univ,L.top⟩) := by
  have v : Fin n := ⟨0,by omega⟩
  have hs : (univ : Finset (Fin n)) ≠ {v} := by
    intro e
    have h0 : (⟨0,by omega⟩ : Fin n) ∈ (univ : Finset (Fin n)) := mem_univ _
    have h1 : (⟨1,by omega⟩ : Fin n) ∈ (univ : Finset (Fin n)) := mem_univ _
    rw [e,mem_singleton] at h0 h1
    have := h0.trans h1.symm
    simp [Fin.ext_iff] at this
  obtain ⟨d,hd,_⟩ := L.point_child (p := ⟨univ,L.top⟩) (mem_univ v) hs
  exact ⟨⟨d,hd⟩⟩

end Family
end Reservations.Laminar
