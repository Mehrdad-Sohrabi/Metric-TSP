import Reservations.PathBlockTrees
import Reservations.Adjacencies

/-!
# Spanning trees of the children graphs and the prescribed adjacency list

Steps 1 and 3 of the §6 plan in `Notes/Paths.md`, without the price identity.

The children of a region are indexed by `Fin R.children.card`, following
`PairBridge`'s indexing of the final shores. The full labels lift the
region graph to these indices. The children graph is connected, so every
spanning forest of the full labels has exactly one edge fewer than there
are children (`Region.tree_card`), and every acyclic set of full labels
extends to such a forest (`Region.exists_tree`).

A choice of spanning forest in every region gives a `Grid.Prescription`
(`ChildTrees.prescription`): one paid adjacency per tree edge. Its size
condition is the edge count above, and distinctness follows from the
uniqueness of the parent of a child.
-/

noncomputable section
namespace Reservations.Bands.Region
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic

variable {n : ℕ} {c x : Vec n} {d : Bands c x} (R : Region d)

/-- An indexing of the children of a region. -/
def kids : Fin R.children.card ≃ ↥R.children := R.children.equivFin.symm

/-- The child with a given index. -/
def kid (i : Fin R.children.card) : Piece n := (R.kids i).val

theorem kid_inj : Function.Injective R.kid :=
  fun _ _ h => R.kids.injective (Subtype.ext h)

theorem kid_mem (i : Fin R.children.card) : R.kid i ∈ R.children := (R.kids i).property

theorem kid_onto {V : Piece n} (hv : V ∈ R.children) : ∃ i, R.kid i = V := by
  obtain ⟨i,hi⟩ := R.kids.surjective ⟨V,hv⟩
  exact ⟨i,congrArg Subtype.val hi⟩

/-- Pairs of children that are adjacent in the region graph. -/
def full : Labels R.children.card :=
  univ.filter (Sym2.lift ⟨fun i j => R.graph.Adj (R.kid i) (R.kid j),
    fun _ _ => propext ⟨Adj.symm, Adj.symm⟩⟩)

theorem mem_full {i j : Fin R.children.card} :
    s(i,j) ∈ R.full ↔ R.graph.Adj (R.kid i) (R.kid j) := by
  rw [full,mem_filter,and_iff_right (mem_univ _)]
  rfl

theorem full_sub : R.full ⊆ TSPGap.edgeFinset R.children.card := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have h : i ≠ j := fun h => (R.mem_full.mp he).ne (congrArg R.kid h)
    simpa [TSPGap.edgeFinset] using h

theorem full_adj {i j : Fin R.children.card} :
    (edgeGraph R.full).Adj i j ↔ R.graph.Adj (R.kid i) (R.kid j) := by
  rw [edgeGraph_adj,R.mem_full]
  exact and_iff_left_of_imp fun h he => h.ne (congrArg R.kid he)

/-- The lifted children graph is connected. -/
theorem full_reach (i j : Fin R.children.card) : (edgeGraph R.full).Reachable i j := by
  have h := R.graph_connected _ (R.kid_mem i) _ (R.kid_mem j)
  refine propagate_reachable h
    (fun V => ∀ k, R.kid k = V → (edgeGraph R.full).Reachable i k)
    (fun k hk => by rw [R.kid_inj hk]) ?_ j rfl
  intro V W hV hw k hk
  obtain ⟨l,hl⟩ := R.kid_onto hw.2.1
  exact (hV _ hl).trans (R.full_adj.mpr (by rw [hl,hk]; exact hw.1)).reachable

theorem numComp_full : numComp R.full = 1 := by
  have h2 := R.two_children
  let o : Fin R.children.card := ⟨0,by omega⟩
  unfold numComp
  rw [Fintype.card_eq_one_iff]
  refine ⟨(edgeGraph R.full).connectedComponentMk o, fun C => ?_⟩
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h v => exact SimpleGraph.ConnectedComponent.sound (R.full_reach v o)

/-- A spanning forest of the children graph has one edge fewer than there are
children. -/
theorem tree_card {T : Labels R.children.card} (h : Forest T R.full) :
    T.card + 1 = R.children.card := by
  have hc := h.count R.full_sub
  rw [R.numComp_full] at hc
  exact_mod_cast hc

/-- Every acyclic set of full labels extends to a spanning forest. -/
theorem exists_tree {A : Labels R.children.card} (ha : A ⊆ R.full)
    (hac : (edgeGraph A).IsAcyclic) : ∃ T, Forest T R.full ∧ A ⊆ T :=
  extend R.full_sub ha hac

theorem exists_spanning : ∃ T, Forest T R.full := by
  obtain ⟨T,h,-⟩ := R.exists_tree (empty_subset _)
    (by rw [edgeGraph_empty]; exact SimpleGraph.isAcyclic_bot)
  exact ⟨T,h⟩

end Reservations.Bands.Region

namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic

variable {n : ℕ} {c x : Vec n} {D : Bands c x}

/-- A spanning forest of the children graph of every region. -/
structure ChildTrees (D : Bands c x) where
  tree : ∀ R : D.Region, Labels R.children.card
  forest : ∀ R, Forest (tree R) R.full

namespace ChildTrees
variable (C : ChildTrees D)

theorem exists_trees : Nonempty (ChildTrees D) := by
  choose T h using fun R : D.Region => R.exists_spanning
  exact ⟨⟨T,h⟩⟩

/-- The two child indices of a tree edge. -/
def ends (R : D.Region) (e : ↥(C.tree R)) : Fin R.children.card × Fin R.children.card :=
  e.val.out

theorem ends_mk (R : D.Region) (e : ↥(C.tree R)) :
    s((C.ends R e).1, (C.ends R e).2) = e.val :=
  Quot.out_eq _

theorem ends_full (R : D.Region) (e : ↥(C.tree R)) :
    s((C.ends R e).1, (C.ends R e).2) ∈ R.full :=
  (C.ends_mk R e) ▸ (C.forest R).sub e.property

/-- The paid adjacency of a tree edge. -/
def adj (R : D.Region) (e : ↥(C.tree R)) : Adjacency D :=
  ⟨R, R.kid (C.ends R e).1, R.kid (C.ends R e).2, R.kid_mem _, R.kid_mem _,
    R.mem_full.mp (C.ends_full R e)⟩

/-- All tree edges, over all regions. -/
abbrev Edge := Σ R : D.Region, ↥(C.tree R)

/-- Equal endpoints force the same region and the same tree edge. -/
theorem adj_inj {R S : D.Region} {e : ↥(C.tree R)} {f : ↥(C.tree S)}
    (h : (C.adj R e).endpoints = (C.adj S f).endpoints) :
    (⟨R,e⟩ : C.Edge) = ⟨S,f⟩ := by
  have hmem : R.kid (C.ends R e).1 ∈ (C.adj S f).endpoints := by
    rw [← h]; exact mem_insert_self _ _
  have hRS : R = S := by
    rcases mem_insert.mp hmem with h1 | h1
    · exact child_unique (R.kid_mem _) (by rw [h1]; exact S.kid_mem _)
    · exact child_unique (R.kid_mem _) (by rw [mem_singleton.mp h1]; exact S.kid_mem _)
  subst hRS
  have hset := congrArg (fun s : Finset (Piece n) => (s : Set (Piece n))) h
  simp only [Adjacency.endpoints, adj, coe_insert, coe_singleton] at hset
  have hval : e.val = f.val := by
    rw [← C.ends_mk R e, ← C.ends_mk R f]
    rcases Set.pair_eq_pair_iff.mp hset with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [R.kid_inj h1, R.kid_inj h2]
    · rw [R.kid_inj h1, R.kid_inj h2, Sym2.eq_swap]
  have hef : e = f := Subtype.ext hval
  subst hef
  rfl

/-- The prescribed adjacency list: one paid link per tree edge. -/
def prescription : Prescription D where
  count := Fintype.card C.Edge
  link i := .paid (C.adj ((Fintype.equivFin C.Edge).symm i).1
    ((Fintype.equivFin C.Edge).symm i).2)
  mid := ∅
  distinct := by
    intro i j a b hi hj hab
    have ha := Link.paid.inj hi
    have hb := Link.paid.inj hj
    subst ha hb
    exact (Fintype.equivFin C.Edge).symm.injective (C.adj_inj hab)
  size := by
    intro R
    rw [← R.tree_card (C.forest R)]
    congr 1
    let e := (Fintype.equivFin C.Edge).symm
    have hp : ∀ i, (Link.paid (C.adj (e i).1 (e i).2)).parent = some R ↔ (e i).1 = R := by
      intro i
      simp [Link.parent, adj]
    rw [Finset.filter_congr (fun i _ => hp i), ← Fintype.card_subtype, ← Fintype.card_coe]
    exact Fintype.card_congr ((e.subtypeEquiv (fun i => Iff.rfl)).trans (Equiv.sigmaSubtype R))

end ChildTrees
end Reservations.Grid
