import Reservations.SpokeTop
import Reservations.RealizedCells

/-!
# Realized low trees selected by the spoke endpoints

For each level the input is just a set of contacts outside the active
removals. They select components in the ordinary low prefix. We derive
all the closure, cardinality and disjointness properties used to retain
a credit for those components in the price of the original full list.
-/

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {t : ℝ} {j : ℤ}

def spanAt (F : Labels n) (a : Fin n) := compVerts ((edgeGraph F).connectedComponentMk a)

theorem spanAt_mem {F : Labels n} {a b : Fin n} :
    b ∈ spanAt F a ↔ (edgeGraph F).Reachable a b := by
  rw [spanAt,mem_compVerts]
  exact ⟨fun e => SimpleGraph.ConnectedComponent.exact e.symm,
    fun h => (SimpleGraph.ConnectedComponent.sound h).symm⟩

theorem spanAt_closed (F : Labels n) (a : Fin n) : PrefixClosed F (spanAt F a) :=
  fun _ hb _ hr => spanAt_mem.mpr ((spanAt_mem.mp hb).trans hr)

theorem closed_tree {F : Labels n} {K : Piece n} (cl : PrefixClosed F K) {a b : Fin n}
    (ha : a ∈ K) (r : (edgeGraph F).Reachable a b) :
    (edgeGraph (F ∩ insideEdges K)).Reachable a b := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a' b' c' h q ih =>
    have hb := cl a' ha b' h.reachable
    obtain ⟨hm,hne⟩ := edgeGraph_adj.mp h
    have hmem : s(a',b') ∈ F ∩ insideEdges K := by
      refine mem_inter.mpr ⟨hm,mem_insideEdges.mpr ⟨?_,?_⟩⟩
      · rwa [Sym2.mk_isDiag_iff]
      · intro z hz
        rcases Sym2.mem_iff.mp hz with rfl|rfl
        · exact ha
        · exact hb
    exact (edgeGraph_adj.mpr ⟨hmem,hne⟩).reachable.trans (ih hb)

def reached (P : Schedules d hx) (T : Labels n) (t : ℝ) (contacts : Piece n) :=
  contacts.image (spanAt (T ∩ P.lowPrefix t))

def reachedTree (P : Schedules d hx) (T : Labels n) (t : ℝ) (K : Piece n) :=
  (T ∩ P.lowPrefix t) ∩ insideEdges K

theorem reached_card (hT : Greedy P.priorityKey T) {contacts K : Piece n}
    (hK : K ∈ P.reached T t contacts) :
    (P.reachedTree T t K).card + 1 = K.card := by
  obtain ⟨a,-,rfl⟩ := mem_image.mp hK
  refine card_spanning (compVerts_nonempty _) inter_subset_right ?_ ?_
  · intro b hb v hv
    exact closed_tree (spanAt_closed _ _) hb
      ((spanAt_mem.mp hb).symm.trans (spanAt_mem.mp hv))
  · exact isAcyclic_of_subset (inter_subset_left.trans inter_subset_left)
      (isAcyclic_edgeGraph_of_isSpanningTree hT.tree)

theorem reached_prefix (hT : Greedy P.priorityKey T) (ht : 0 < t)
    (contacts : Piece n)
    (free : ∀ i ∈ P.active t, Disjoint (P.U i ∪ P.V i) contacts) :
    P.PrefixPieces T t (P.reached T t contacts) (P.reachedTree T t) := by
  refine ⟨?_,?_,?_,fun _ _ => inter_subset_right,
    fun _ _ => (filter_subset _ _).trans inter_subset_left⟩
  · intro K hK L hL hne
    obtain ⟨a,-,rfl⟩ := mem_image.mp hK
    obtain ⟨b,-,rfl⟩ := mem_image.mp hL
    refine disjoint_left.mpr fun v hv hv' => hne ?_
    exact congrArg compVerts ((mem_compVerts.mp hv).symm.trans (mem_compVerts.mp hv'))
  · intro K hK
    obtain ⟨a,-,rfl⟩ := mem_image.mp hK
    exact spanAt_closed _ _
  · intro i hi K hK
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hK
    refine disjoint_left.mpr fun b hb hb' => disjoint_left.mp (free i hi) ?_ ha
    rcases mem_union.mp hb with hu|hv
    · apply mem_union.mpr
      left
      have p := P.prefix_cell hT ht hi (P.U_cell i) subset_union_left
      rw [← p] at hu ⊢
      exact mem_compVerts.mpr ((mem_compVerts.mp hb').symm.trans (mem_compVerts.mp hu))
    · apply mem_union.mpr
      right
      have p := P.prefix_cell hT ht hi (P.V_cell i) subset_union_right
      rw [← p] at hv ⊢
      exact mem_compVerts.mpr ((mem_compVerts.mp hb').symm.trans (mem_compVerts.mp hv))

/-- The levels, cutoffs and contact vertices determine a valid family.
There is no user-supplied condition on reachability, trees or any
global LP deficit. -/
def WindowFamily.fromContacts (hT : Greedy P.priorityKey T) (levels : Finset ℤ)
    (h : ℤ → ℝ) (contacts : ℤ → Piece n)
    (widths : ∀ j ∈ levels, h j ∈ Set.Ioc 0 0.07204)
    (free : ∀ j ∈ levels, ∀ i ∈ P.active (ceiling d j (h j)),
      Disjoint (P.U i ∪ P.V i) (contacts j)) : WindowFamily P T :=
  WindowFamily.ofTop levels h
    (fun j => P.reached T (ceiling d j (h j)) (contacts j))
    (fun j => P.reachedTree T (ceiling d j (h j))) widths
    (fun j hj => reached_prefix hT
      ((floor_pos d j).trans_le (floor_ceiling d j (widths j hj).1.le))
      (contacts j) (free j hj))

end Reservations.Bands.Schedules
