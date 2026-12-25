import RecursiveTSP.Geometry
import RecursiveTSP.Exclusions
import RecursiveTSP.Bundles

/-! The laminar construction gives edge-disjoint bundles even if the marked
unions cross. This argument does not require a matching of children. -/

noncomputable section
namespace RecursiveTSP
open Finset TSPGap
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : Fin n}

abbrev Shore (n : ℕ) := Finset (Fin n)

structure LaminarTree (n : ℕ) where
  nodes : Finset (Shore n)
  nested : ∀ P ∈ nodes, ∀ Q ∈ nodes, P ⊆ Q ∨ Q ⊆ P ∨ Disjoint P Q

namespace LaminarTree
variable {H : LaminarTree n} {A B P Q : Shore n}

structure Child (H : LaminarTree n) (A P : Shore n) : Prop where
  small : A ∈ H.nodes
  big : P ∈ H.nodes
  lt : A ⊂ P
  max : ∀ X ∈ H.nodes, A ⊆ X → X ⊂ P → A = X

/-- A node below a parent and meeting one child lies inside that child. -/
theorem Child.absorb (a : H.Child A P)
    (hQ : Q ∈ H.nodes) (hq : Q ⊂ P) {u : Fin n} (hu : u ∈ A) (hq' : u ∈ Q) :
    Q ⊆ A := by
  rcases H.nested A a.small Q hQ with h | h | h
  · exact (a.max Q hQ h hq) ▸ Subset.rfl
  · exact h
  · exact (disjoint_left.mp h hu hq').elim

theorem Child.unique (a : H.Child A P) (b : H.Child B P)
    {u : Fin n} (hu : u ∈ A) (hv : u ∈ B) : A = B :=
  Subset.antisymm (b.absorb a.small a.lt hv hu) (a.absorb b.small b.lt hu hv)

/-- The supporting parent of any link is its unique minimal common ancestor. -/
theorem parent_le {u v : Fin n} (ha : H.Child A P) (hb : H.Child B P)
    (hd : Disjoint A B) (hu : u ∈ A) (hv : v ∈ B)
    (hQ : Q ∈ H.nodes) (hqu : u ∈ Q) (hqv : v ∈ Q) : P ⊆ Q := by
  rcases H.nested P ha.big Q hQ with h | h | h
  · exact h
  · by_contra hnot
    exact disjoint_left.mp hd (ha.absorb hQ ⟨h,hnot⟩ hu hqu hqv) hv
  · exact disjoint_left.mp h (ha.lt.1 hu) hqu |>.elim

theorem between_swap (A B : Shore n) : betweenEdges B A = betweenEdges A B := by
  ext e
  constructor
  · rintro h
    obtain ⟨u, hu, v, hv, he⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,v,hv,u,hu,he.trans Sym2.eq_swap⟩
  · rintro h
    obtain ⟨u, hu, v, hv, he⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,v,hv,u,hu,he.trans Sym2.eq_swap⟩

theorem shared_label {A' B' : Shore n} {e : Sym2 (Fin n)}
    (ha : H.Child A P) (hb : H.Child B P) (hd : Disjoint A B)
    (ha' : H.Child A' Q) (hb' : H.Child B' Q) (hd' : Disjoint A' B')
    (he : e ∈ betweenEdges A B) (he' : e ∈ betweenEdges A' B') :
    betweenEdges A B = betweenEdges A' B' := by
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  obtain ⟨s,hs,t,ht,heq⟩ := (mem_filter.mp he').2
  rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hp := parent_le ha hb hd hu hv ha'.big (ha'.lt.1 hs) (hb'.lt.1 ht)
    have hq := parent_le ha' hb' hd' hs ht ha.big (ha.lt.1 hu) (hb.lt.1 hv)
    obtain rfl := Subset.antisymm hp hq
    rw [ha.unique ha' hu hs, hb.unique hb' hv ht]
  · have hp := parent_le ha hb hd hu hv ha'.big (hb'.lt.1 ht) (ha'.lt.1 hs)
    have hq := parent_le ha' hb' hd' hs ht ha.big (hb.lt.1 hv) (ha.lt.1 hu)
    obtain rfl := Subset.antisymm hp hq
    rw [ha.unique hb' hu ht, hb.unique ha' hv hs, between_swap A' B']
end LaminarTree

/-- The price and child data to be supplied by the surviving links of a grid. -/
structure Marking (c x : Sym2 (Fin n) → ℝ) (r : Fin n) where
  tree : LaminarTree n
  family : Finset (Labels n)
  floor : Labels n → ℝ
  floor_nn : ∀ h ∈ family, 0 ≤ floor h
  price : ∀ h ∈ family, ∀ e ∈ h, 0 < x e → floor h ≤ c e
  sibling : ∀ h ∈ family, ∃ A B P : Shore n, tree.Child A P ∧ tree.Child B P ∧
    Geometry.Marked x r A B ∧ h = betweenEdges A B

namespace Marking
variable (m : Marking c x r)

theorem disjoint : (m.family : Set (Labels n)).PairwiseDisjoint id := by
  intro i hi j hj hij
  obtain ⟨A,B,P,a,b,g,rfl⟩ := m.sibling i hi
  obtain ⟨C,D,Q,d,e,f,rfl⟩ := m.sibling j hj
  exact disjoint_left.mpr fun _ h h' => hij
    (LaminarTree.shared_label a b g.sep d e f.sep h h')

def bundles (hx : x ∈ subtourLP n) : Bundles c x where
  family := m.family
  floor := m.floor
  floor_nn := m.floor_nn
  price := m.price
  disjoint := m.disjoint
  mass := by
    intro h hh
    obtain ⟨A,B,_,_,_,g,rfl⟩ := m.sibling h hh
    rw [sum_betweenEdges x g.sep]
    exact g.mass hx
  offDiag := by
    intro h hh e he
    obtain ⟨A,B,_,_,_,g,rfl⟩ := m.sibling h hh
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,fun h => disjoint_left.mp g.sep hu
      ((Sym2.mk_isDiag_iff.mp h).symm ▸ hv)⟩

theorem exterior (hx : x ∈ subtourLP n) (h : ↥m.family) :
    ∃ A B U V, h.val = betweenEdges A B ∧ Geometry.Marked x r A B ∧
      Geometry.Extremal x r A B U ∧ Geometry.Extremal x r B A V ∧ Disjoint U V ∧
      Geometry.ExteriorData x r (U ∪ V) (Geometry.side U V) (Geometry.side V U)
        (Geometry.exclusions x A B U V) := by
  obtain ⟨A,B,_,_,_,g,he⟩ := m.sibling h.val h.property
  obtain ⟨U,V,hu,hv,hd,hext⟩ := Geometry.exists_exterior_data hx g
  exact ⟨A,B,U,V,he,g,hu,hv,hd,hext⟩

end Marking
end RecursiveTSP
