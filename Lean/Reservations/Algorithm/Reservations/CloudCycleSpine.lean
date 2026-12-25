import Reservations.CloudCycleCable
import Reservations.CloudCycleEdges
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Tree paths between contacts remain on the chosen side of an early-class separator. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

def spine (L : d.Schedules hx) (T : Labels (n+1)) (i : Fin L.m) : Labels (n+1) :=
  (T ∩ L.lowPrefix (Route.top L i)).filter fun e =>
    ∃ U ∈ contacts L i, ∃ V ∈ contacts L i, ∃ u ∈ U, ∃ v ∈ V,
      (edgeGraph (T ∩ L.lowPrefix (Route.top L i))).Reachable u v ∧
      ¬ (edgeGraph (T.erase e)).Reachable u v

theorem spine_sub : spine L T i ⊆ T ∩ L.lowPrefix (Route.top L i) :=
  filter_subset _ _

theorem spine_reach (hT : Bands.Greedy L.priorityKey T)
    (hU : U ∈ contacts L i) (hV : V ∈ contacts L i) (hu : u ∈ U) (hv : v ∈ V)
    (path : (edgeGraph (L.lowPrefix (Route.top L i))).Reachable u v) :
    (edgeGraph (spine L T i)).Reachable u v := by
  rw [← hT.prefix_reach _ (L.lowPrefix_down (top_band L i).pos)] at path
  exact CutTree.prune (isAcyclic_edgeGraph_of_isSpanningTree hT.tree) inter_subset_left path
    (fun _ h cut => mem_filter.mpr ⟨h,_,hU,_,hV,_,hu,_,hv,path,cut⟩)

def traced (L : d.Schedules hx) (T : Labels (n+1)) (i : Fin L.m) : Piece (n+1) :=
  univ.filter fun u => (∃ U ∈ contacts L i, u ∈ U) ∨ ∃ e ∈ spine L T i, u ∈ e

theorem traced_contact (hU : U ∈ contacts L i) (hu : u ∈ U) : u ∈ traced L T i :=
  mem_filter.mpr ⟨mem_univ _,.inl ⟨U,hU,hu⟩⟩

theorem traced_spine (h : e ∈ spine L T i) (hu : u ∈ e) : u ∈ traced L T i :=
  mem_filter.mpr ⟨mem_univ _,.inr ⟨e,h,hu⟩⟩

theorem spine_inside {K : Piece (n+1)}
    (hit : ∀ U ∈ contacts L i, U ⊆ K)
    (travel : ∀ a ∈ K, ∀ b ∈ K,
      (edgeGraph (T ∩ L.lowPrefix (Route.top L i))).Reachable a b →
      (edgeGraph ((T ∩ L.lowPrefix (Route.top L i)) ∩ insideEdges K)).Reachable a b) :
    traced L T i ⊆ K := by
  intro w hw
  rcases (mem_filter.mp hw).2 with ⟨U,hU,hu⟩|⟨e,he,w⟩
  · exact hit U hU hu
  obtain ⟨_,U,hU,V,hV,u,hu,v,hv,path,cut⟩ := mem_filter.mp he
  by_contra h
  apply cut
  apply (travel _ (hit _ hU hu) _ (hit _ hV hv) path).mono
  apply edgeGraph_mono
  intro f hf
  obtain ⟨hf,inside⟩ := mem_inter.mp hf
  refine mem_erase.mpr ⟨?_,(mem_inter.mp hf).1⟩
  intro eq
  subst f
  exact h ((mem_insideEdges.mp inside).2 _ w)

theorem traced_region : traced L T i ⊆ (L.site i).P := by
  apply spine_inside (fun _ h => (final_cell (stays h)).2)
  intro a ha b _ path
  apply closed_tree _ ha path
  intro a ha b r
  exact (L.site i).upper.absorb ha (r.mono (edgeGraph_mono
    (inter_subset_right.trans (filter_subset _ _))))

theorem connected_side {F : Labels (n+1)} {K Z : Piece (n+1)}
    (boundary : ∀ a ∈ K, ∀ b ∉ K, (edgeGraph F).Adj a b → a ∈ Z)
    (connected : ∀ a ∈ Z, ∀ b ∈ Z, (edgeGraph (F ∩ insideEdges K)).Reachable a b)
    (a) (ha : a ∈ K) (b) (hb : b ∈ K) (path : (edgeGraph F).Reachable a b) :
    (edgeGraph (F ∩ insideEdges K)).Reachable a b := by
  let G := edgeGraph (F ∩ insideEdges K)
  let Inv := fun t => (t ∈ K → G.Reachable a t) ∧ (t ∉ K → ∀ z ∈ Z, G.Reachable a z)
  have base : Inv a := ⟨fun _ => .refl _,fun h => (h ha).elim⟩
  suffices s : Inv b from s.1 hb
  refine Bands.propagate_reachable path Inv base ?_
  intro s t hst edge
  refine ⟨?_,?_⟩
  · intro ht
    by_cases hs : s ∈ K
    · apply (hst.1 hs).trans
      apply SimpleGraph.Adj.reachable
      obtain ⟨he,ne⟩ := edgeGraph_adj.mp edge
      refine edgeGraph_adj.mpr ⟨mem_inter.mpr ⟨he,mem_insideEdges.mpr ⟨?_,?_⟩⟩,ne⟩
      · rwa [Sym2.mk_isDiag_iff]
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl|rfl <;> assumption
    exact hst.2 hs t (boundary _ ht _ hs edge.symm)
  intro ht z hz
  by_cases hs : s ∈ K
  · exact (hst.1 hs).trans (connected s (boundary _ hs _ ht edge) z hz)
  exact hst.2 hs z hz

/-- A region with one early component as its only boundary is convex in the top tree. -/
theorem traced_side (hT : Bands.Greedy L.priorityKey T) {K : Piece (n+1)} {z : Piece (n+1)}
    (hit : ∀ U ∈ contacts L i, U ⊆ K)
    (inside : ∀ u, spanAt (L.lowPrefix (Early.base L i)) u = z → u ∈ K)
    (boundary : ∀ a ∈ K, ∀ b ∉ K, (edgeGraph (L.lowPrefix (Route.top L i))).Adj a b →
      spanAt (L.lowPrefix (Early.base L i)) a = z) : traced L T i ⊆ K := by
  let F := T ∩ L.lowPrefix (Early.base L i)
  let Z := univ.filter fun u => spanAt (L.lowPrefix (Early.base L i)) u = z
  apply spine_inside hit
  apply connected_side (Z:=Z)
  · intro a ha b hb edge
    exact mem_filter.mpr ⟨mem_univ _,boundary _ ha _ hb (edgeGraph_mono inter_subset_right edge)⟩
  intro a ha b hb
  have r : (edgeGraph F).Reachable a b := by
    rw [hT.prefix_reach _ (L.lowPrefix_down (Early.base_band L i).pos)]
    exact span_eq_iff.mp ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have cl : PrefixClosed F Z := by
    intro a ha b path
    exact mem_filter.mpr ⟨mem_univ _,(span_eq_iff.mpr
      (path.mono (edgeGraph_mono inter_subset_right))).symm.trans (mem_filter.mp ha).2⟩
  refine (closed_tree cl ha r).mono (edgeGraph_mono ?_)
  intro e he
  obtain ⟨h,k⟩ := mem_inter.mp he
  obtain ⟨tree,low⟩ := mem_inter.mp h
  obtain ⟨nd,inner⟩ := mem_insideEdges.mp k
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨tree,Early.prefix_mono L (Early.base_band L i).2 low⟩,
    mem_insideEdges.mpr ⟨nd,fun y hy => inside _ (mem_filter.mp (inner y hy)).2⟩⟩

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.traced_side
