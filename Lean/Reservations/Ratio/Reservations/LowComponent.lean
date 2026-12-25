import Reservations.PairTour
import Reservations.Ledger

/-!
# Cells that remain low components after changing the pair order

A sublevel component avoiding all endpoints of active sites is unchanged
in the low Kruskal prefix. Every discarded component contains an endpoint
and thus at most two components are lost per active site.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {T : Labels n} {t : ℝ} {i : Fin P.m}

def touched (t : ℝ) (i : Fin P.m) :=
  ({(edgeGraph (low c t)).connectedComponentMk (P.U_cell i).nonempty.choose,
    (edgeGraph (low c t)).connectedComponentMk (P.V_cell i).nonempty.choose} :
      Finset (edgeGraph (low c t)).ConnectedComponent)

def excluded (t : ℝ) := (P.active t).biUnion (P.touched t)

def clear (t : ℝ) := univ \ P.excluded t

theorem touched_bound (t : ℝ) : (P.excluded t).card ≤ (P.active t).card*2 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ P.active t, 2 :=
      sum_le_sum fun i _ => card_le_two
    _ = _ := by simp

theorem clear_side {C : (edgeGraph (low c t)).ConnectedComponent} (h : C ∈ P.clear t)
    (hi : i ∈ P.active t) {A : Piece n} (ha : A ∈ (P.step i).ends) :
    Disjoint (compVerts C) A := by
  refine disjoint_left.mpr fun v hv hv' => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i,hi,?_⟩)
  have lower : d.F (P.site i).level ⊆ low c t :=
    (P.lower_prefix hi).trans (filter_subset _ _)
  have eq {U : Piece n} (hu : d.Cell (P.site i).level U) (hv' : v ∈ U) :
      C = (edgeGraph (low c t)).connectedComponentMk hu.nonempty.choose :=
    (mem_compVerts.mp hv).symm.trans (SimpleGraph.ConnectedComponent.sound
      ((hu.reach hv' hu.nonempty.choose_spec).mono (edgeGraph_mono lower)))
  rcases mem_insert.mp ha with rfl|ha
  · exact mem_insert.mpr (.inl (eq (P.U_cell i) hv'))
  have e := mem_singleton.mp ha
  subst A
  exact mem_insert.mpr (.inr (mem_singleton.mpr (eq (P.V_cell i) hv')))

theorem clear_link (hT : Greedy P.priorityKey T) (ht : 0 < t)
    {C : (edgeGraph (low c t)).ConnectedComponent} (h : C ∈ P.clear t)
    {a b : Fin n} (ha : a ∈ compVerts C) (hb : b ∈ compVerts C)
    (adj : (edgeGraph (low c t)).Adj a b) :
    (edgeGraph (T ∩ P.lowPrefix t)).Reachable a b := by
  have edge := (edgeGraph_adj.mp adj).1
  rcases mem_union.mp (P.prefix_cover hT ht edge) with within|charges
  · obtain ⟨B,_,hin⟩ := mem_biUnion.mp within
    have mem := (mem_insideEdges.mp hin).2
    exact SimpleGraph.ConnectedComponent.exact
      ((mem_compVerts.mp (mem a (Sym2.mem_mk_left a b))).trans
        (mem_compVerts.mp (mem b (Sym2.mem_mk_right a b))).symm)
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp charges
  have touch := (P.stage_spec (mem_filter.mp he).2).1.2
  have off {A : Piece n} (hm : A ∈ (P.step i).ends) : s(a,b) ∉ cutEdges A := by
    intro m
    rcases mem_cutEdges_pair.mp m with m|m
    · exact disjoint_left.mp (P.clear_side h hi hm) ha m.1
    · exact disjoint_left.mp (P.clear_side h hi hm) hb m.1
  exact ((mem_union.mp touch).elim (off (mem_insert_self _ _))
    (off (mem_insert_of_mem (mem_singleton_self _)))).elim

def liftCell (T : Labels n) (t : ℝ) (C : (edgeGraph (low c t)).ConnectedComponent) :=
  P.atCell T t (compVerts_nonempty C)

theorem lift_eq (hT : Greedy P.priorityKey T) (ht : 0 < t)
    {C : (edgeGraph (low c t)).ConnectedComponent} (h : C ∈ P.clear t) :
    compVerts (P.liftCell T t C) = compVerts C := by
  let a := (compVerts_nonempty C).choose
  have ha : a ∈ compVerts C := (compVerts_nonempty C).choose_spec
  have ea := mem_compVerts.mp ha
  let G := edgeGraph (T ∩ P.lowPrefix t)
  ext b
  rw [mem_compVerts]
  constructor
  · intro he
    have hr : G.Reachable b a := SimpleGraph.ConnectedComponent.exact he
    have sub : T ∩ P.lowPrefix t ⊆ low c t := inter_subset_right.trans (filter_subset _ _)
    exact mem_compVerts.mpr
      ((SimpleGraph.ConnectedComponent.sound (hr.mono (edgeGraph_mono sub))).trans ea)
  intro hb
  have hr : (edgeGraph (low c t)).Reachable a b :=
    SimpleGraph.ConnectedComponent.exact (ea.trans (mem_compVerts.mp hb).symm)
  have reach : b ∈ compVerts C ∧ G.Reachable a b := by
    refine propagate_reachable hr (fun v => v ∈ compVerts C ∧ G.Reachable a v)
      ⟨ha,SimpleGraph.Reachable.refl _⟩ ?_
    rintro u v ⟨hu,reach⟩ adj
    have hv := mem_compVerts.mpr ((SimpleGraph.ConnectedComponent.sound
      adj.reachable.symm).trans (mem_compVerts.mp hu))
    exact ⟨hv,reach.trans (P.clear_link hT ht h hu hv adj)⟩
  exact SimpleGraph.ConnectedComponent.sound reach.2.symm

end Reservations.Bands.Schedules
