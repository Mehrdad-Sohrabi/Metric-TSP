import Reservations.PathConclusion

/-!
# Connectivity of the realized search forest
Before buying any labels the regional graph is viewed as the exterior
edges and every possible child adjacency. Each path in this graph
lifts to a path in the realized tree, independently of the purchases.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Search
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {T : Labels q.final.card} {p : Vec q.final.card}
  {G : Edges n} {l : Label q.final.card → Label n}

def scaffold (G : Edges n) : SimpleGraph (Fin n) where
  Adj u v := (support G).Adj u v ∨
    ∃ i j, s(i,j) ∈ q.F ∧ u ∈ q.U i ∧ v ∈ q.U j
  symm := by
    constructor
    rintro u v (h|⟨i,j,he,hu,hv⟩)
    · exact .inl h.symm
    exact .inr ⟨j,i,by rwa [Sym2.eq_swap],hv,hu⟩
  loopless := by
    constructor
    rintro u (h|⟨i,j,he,hu,hv⟩)
    · exact h.ne rfl
    exact disjoint_left.mp (q.adjacency_apart _ _ he) hu hv

theorem no_loops (hT : SearchTree q.F p T) (hl : ∀ e ∈ T, l e ∈ labels q.U e)
    (hf : ∀ e ∈ G, ¬ e.IsDiag) : ∀ e ∈ G + copies T l, ¬ e.IsDiag := by
  intro e he
  rcases Multiset.mem_add.mp he with h|h
  · exact hf _ h
  obtain ⟨e,hedge,rfl⟩ := mem_copies.mp h
  induction e using Sym2.ind with
  | _ i j =>
    have hh : l s(i,j) ∈ betweenEdges (q.U i) (q.U j) := hl _ hedge
    obtain ⟨u,hu,v,hv,he'⟩ := (mem_filter.mp hh).2
    rw [he',Sym2.mk_isDiag_iff]
    rintro rfl
    exact disjoint_left.mp (q.adjacency_apart _ _ (hT.sub hedge)) hu hv

theorem connected (hT : SearchTree q.F p T) (hl : ∀ e ∈ T, l e ∈ labels q.U e)
    (hG : ∀ i, Joined G (q.U i)) (hs : (q.scaffold G).Connected) :
    (support (G+copies T l)).Connected := by
  have : Nonempty (Fin n) := hs.nonempty
  let F := G+copies T l
  have hmono : support G ≤ support F := by
    intro i j h
    exact ⟨Multiset.mem_add.mpr (.inl h.1),h.ne⟩
  have hpiece (i) : Joined F (q.U i) := fun _ ha _ hb => (hG i _ ha _ hb).mono hmono
  have step {u v : Fin n} (h : (q.scaffold G).Adj u v) : (support F).Reachable u v := by
    rcases h with h|⟨i,j,he,hu,hv⟩
    · exact (hmono h).reachable
    have hn : i ≠ j := fun h => (q.mem_F.mp he).ne (congrArg q.U h)
    have hr : (edgeGraph T).Reachable i j := by
      rw [hT.complete]
      exact (edgeGraph_adj.mpr ⟨he,hn⟩).reachable
    refine propagate_reachable hr (fun k => ∀ b ∈ q.U k, (support F).Reachable u b)
      (hpiece i _ hu) ?_ v hv
    intro a b ha hab v hv
    have hm := (edgeGraph_adj.mp hab).1
    have hl' : l s(a,b) ∈ betweenEdges (q.U a) (q.U b) := hl _ hm
    obtain ⟨r,hr,s',hs',hlabel⟩ := (mem_filter.mp hl').2
    have hne : r ≠ s' := fun h => disjoint_left.mp (q.adjacency_apart _ _ (hT.sub hm)) hr (h.symm ▸ hs')
    have hadj : (support F).Adj r s' :=
      ⟨Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨_,hm,hlabel⟩)),hne⟩
    exact ((ha _ hr).trans hadj.reachable).trans (hpiece _ _ hs' _ hv)
  refine ⟨fun a b => ?_⟩
  exact propagate_reachable (hs.preconnected a b) ((support F).Reachable a)
    (.refl _) (fun _ _ h he => h.trans (step he))

end Reservations.Bands.Region.Schedule
