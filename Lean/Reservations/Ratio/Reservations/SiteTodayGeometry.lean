import Reservations.SiteTodayPiece
import Reservations.PairBridge
import Reservations.RemovalMap
/-!
# The pieces in the ordinary low prefix (§11)

A contacted child selects a unique piece. Every child of that piece
is final in the same region. A good contact supplies the cut test,
a physical low edge, and a connected nonempty remainder.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes.PieceBudget
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {a b : Fin n} {U V K : Piece n} {t : ℝ}
  {i k : Fin L.m} {T : Labels n}

def part (L : d.Schedules hx) (t : ℝ) (V : Piece n) :=
  if h : V.Nonempty then spanAt (L.lowPrefix t) h.choose else ∅

def Band (d : Bands c x) (j : ℤ) (t : ℝ) := d.s j < t ∧ t ≤ d.s (j+1)

theorem Band.active (w : Band d j t) (h : (L.site i).level = j) : i ∈ L.active t := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [Bands.Schedules.price,h,← d.succ]
  exact w

theorem Band.pos (w : Band d j t) : 0 < t := (d.positive _).trans w.1

def Located (L : d.Schedules hx) (j : ℤ) (t : ℝ) (K : Piece n) :=
  ∃ i : Fin L.m, ∃ V, (L.site i).level = j ∧ V ∈ (L.localPlan (L.site i)).final ∧
    part L t V = K

theorem part_eq (w : Band d j t) (hi : (L.site i).level = j)
    (hv : d.Cell j V) (ha : a ∈ V) :
    part L t V = spanAt (L.lowPrefix t) a := by
  have sub : d.F j ⊆ L.lowPrefix t := by rw [← hi]; exact L.lower_prefix (w.active hi)
  rw [part,dite_eq_left hv.nonempty]
  have e := (hv.reach hv.nonempty.choose_spec ha).mono (edgeGraph_mono sub)
  exact congrArg compVerts (SimpleGraph.ConnectedComponent.sound e)

theorem final_away {R : d.Region} (hv : V ∈ (L.localPlan R).final) (k : Fin L.m) :
    V ∉ (L.step k).ends := by
  intro h
  have site := Grid.child_unique (L.removal_parent k h) ((L.localPlan R).final_sub hv)
  have hk := L.in_plan k
  rw [site] at hk
  exact disjoint_left.mp (L.localPlan R).final_disjoint hv (mem_biUnion.mpr ⟨_,hk,h⟩)

theorem end_exists {R : d.Region} (h : V ∈ R.children) (off : V ∉ (L.localPlan R).final) :
    ∃ k : Fin L.m, V ∈ (L.step k).ends := by
  rw [(L.localPlan R).children_split] at h
  obtain ⟨s,hs,he⟩ := mem_biUnion.mp ((mem_union.mp h).resolve_left off)
  let a : L.Site := ⟨R,⟨s,hs⟩⟩
  refine ⟨L.enum.symm a,?_⟩
  simp only [Bands.Schedules.step]
  rw [Equiv.apply_symm_apply]
  exact he

theorem active_separate (w : Band d j t) (hi : (L.site i).level = j)
    (hv : V ∈ (L.localPlan (L.site i)).final) (hk : k ∈ L.active t) :
    Disjoint (L.U k ∪ L.V k) V := by
  have eq := L.active_same hk (w.active hi)
  have cell : d.Cell (L.site k).level V := by
    rw [eq]
    exact ((L.site i).mem_children.mp ((L.localPlan _).final_sub hv)).1
  have no := final_away hv k
  have u : L.U k ≠ V := fun e => no (e ▸ (show L.U k ∈ (L.step k).ends from mem_insert_self _ _))
  have v : L.V k ≠ V := fun e => no (e ▸ (show L.V k ∈ (L.step k).ends from mem_insert_of_mem (mem_singleton_self _)))
  exact disjoint_union_left.mpr ⟨(L.U_cell _).separate cell u,(L.V_cell _).separate cell v⟩

theorem avoid_prefix (hk : k ∈ L.active t)
    (r : (edgeGraph (L.lowPrefix t)).Reachable a b) (ha : a ∈ L.U k ∪ L.V k) :
    b ∈ L.U k ∪ L.V k := by
  by_contra hn
  obtain ⟨p⟩ := r
  obtain ⟨e,_,hs,hd⟩ := p.exists_boundary_dart (↑(L.U k ∪ L.V k) : Set (Fin n)) ha hn
  apply L.prefix_avoids hk (edgeGraph_adj.mp e.adj).1
  rcases mem_union.mp hs with hu|hv
  · exact mem_union.mpr (.inl (mem_cutEdges_pair.mpr
      (.inl ⟨hu,fun h => hd (mem_union.mpr (.inl h))⟩)))
  exact mem_union.mpr (.inr (mem_cutEdges_pair.mpr
    (.inl ⟨hv,fun h => hd (mem_union.mpr (.inr h))⟩)))

theorem Located.free (z : Located L j t K) (w : Band d j t) (hk : k ∈ L.active t) :
    Disjoint (L.U k ∪ L.V k) K := by
  obtain ⟨i,V,hi,hv,rfl⟩ := z
  have ne := ((L.site i).mem_children.mp ((L.localPlan _).final_sub hv)).1.nonempty
  rw [part,dite_eq_left ne]
  exact disjoint_left.mpr fun a ha hb =>
    disjoint_left.mp (active_separate w hi hv hk)
      (avoid_prefix hk (spanAt_mem.mp hb).symm ha) ne.choose_spec

theorem Located.proper (z : Located L j t K) (w : Band d j t) : K ≠ univ := by
  obtain ⟨i,V,hi,_,_⟩ := id z
  obtain ⟨u,hu⟩ := (L.U_cell i).nonempty
  exact fun h => disjoint_left.mp (z.free w (w.active hi))
    (mem_union.mpr (.inl hu)) (h.symm ▸ mem_univ u)

theorem Located.root (z : Located L j t K) : ∃ a, K = spanAt (L.lowPrefix t) a := by
  obtain ⟨i,V,_,hv,rfl⟩ := z
  have ne := ((L.site i).mem_children.mp ((L.localPlan _).final_sub hv)).1.nonempty
  exact ⟨ne.choose,by rw [part,dite_eq_left ne]⟩

theorem Located.closed (z : Located L j t K) : PrefixClosed (L.lowPrefix t) K := by
  obtain ⟨a,rfl⟩ := z.root
  exact spanAt_closed _ _

theorem Located.below (z : Located L j t K) (w : Band d j t) : PrefixClosed (d.F j) K := by
  obtain ⟨i,_,hi,_,_⟩ := id z
  have sub : d.F j ⊆ L.lowPrefix t := by rw [← hi]; exact L.lower_prefix (w.active hi)
  exact fun a ha b r => z.closed a ha b (r.mono (edgeGraph_mono sub))

theorem Located.nonempty (z : Located L j t K) : K.Nonempty := by
  obtain ⟨a,rfl⟩ := z.root
  exact ⟨a,spanAt_mem.mpr (SimpleGraph.Reachable.refl _)⟩

theorem Located.connected (z : Located L j t K) : Connected (link c t) (shores d j K) := by
  obtain ⟨a,rfl⟩ := z.root
  exact Cutoff.connected d j (L.lowPrefix t) (filter_subset _ _) a

theorem Located.span (z : Located L j t K) (hT : Bands.Greedy L.priorityKey T)
    (w : Band d j t) (ha : a ∈ K) : spanAt (T ∩ L.lowPrefix t) a = K := by
  obtain ⟨u,rfl⟩ := z.root
  have r := spanAt_mem.mp ha
  ext b
  rw [spanAt_mem,hT.prefix_reach _ (L.lowPrefix_down w.pos),spanAt_mem]
  exact ⟨fun h => r.trans h,fun h => r.symm.trans h⟩

theorem part_member (w : Band d j t) (hi : (L.site i).level = j)
    (hv : V ∈ (L.localPlan (L.site i)).final) (he : part L t V = K) :
    V ∈ shores d j K := by
  have cell : d.Cell j V := by
    rw [← hi]
    exact ((L.site i).mem_children.mp ((L.localPlan _).final_sub hv)).1
  obtain ⟨a,ha⟩ := cell.nonempty
  rw [← he,part_eq w hi cell ha]
  exact mem_image.mpr ⟨a,spanAt_mem.mpr (SimpleGraph.Reachable.refl _),vertex_eq cell ha⟩

theorem final (w : Band d j t) (hi : (L.site i).level = j)
    (hv : V ∈ (L.localPlan (L.site i)).final) (he : part L t V = K) :
    shores d j K ⊆ (L.localPlan (L.site i)).final := by
  have z : Located L j t K := ⟨i,V,hi,hv,he⟩
  have cl := z.below w
  have ksub : K ⊆ (L.site i).P := by
    obtain ⟨cell,sub⟩ := (L.site i).mem_children.mp ((L.localPlan _).final_sub hv)
    have le : L.lowPrefix t ⊆ d.F ((L.site i).level+1) := by
      intro e h
      obtain ⟨m,l⟩ := mem_filter.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨m,l.trans_le (by rw [hi];exact w.2)⟩
    rw [← he,part,dite_eq_left cell.nonempty]
    exact fun _ hu => (L.site i).upper.absorb (sub cell.nonempty.choose_spec)
      ((spanAt_mem.mp hu).mono (edgeGraph_mono le))
  intro U hu
  have child : U ∈ (L.site i).children := (L.site i).mem_children.mpr
    ⟨by rw [hi]; exact shore_cell hu,(shore_sub cl hu).trans ksub⟩
  by_contra no
  obtain ⟨k,h⟩ := end_exists child no
  have ek := Grid.child_unique (L.removal_parent k h) child
  have act : k ∈ L.active t := w.active (by rw [ek,hi])
  obtain ⟨a,ha⟩ := (shore_cell hu).nonempty
  apply disjoint_left.mp (z.free w act) _ (shore_sub cl hu ha)
  rcases mem_insert.mp h with e|e
  · rw [e] at ha;exact mem_union.mpr (.inl ha)
  rw [mem_singleton.mp e] at ha;exact mem_union.mpr (.inr ha)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.final
