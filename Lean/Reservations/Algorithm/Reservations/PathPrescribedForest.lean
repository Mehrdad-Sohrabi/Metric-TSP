import Reservations.PathUnblocked

/-!
# The prescribed forest from ordinary incidence and large bridges
All heavy edges meet the required threshold by failure of removal.
Every spanning forest of these edges and the eligible bridges must
contain the latter. The Kruskal order can be supplied independently.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Paths.Search Residual
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card}

def heavyEdges := q.F.filter fun e =>
  ∃ i j, e = s(i,j) ∧ q.U i ∈ q.ordinary ∧
    ∃ J ∈ q.blocks.blocks, Biconnected R.graph J ∧ q.U i ∈ J ∧
      q.U j ∈ usable R.graph J (q.U i)

def largeBridges := q.F.filter fun e =>
  (edgeGraph q.F).IsBridge e ∧ threshold ≤ Incidence.mass x q.U e

def prescribedPool := q.heavyEdges ∪ q.largeBridges

theorem prescribed_sub : q.prescribedPool ⊆ q.F :=
  union_subset (filter_subset _ _) (filter_subset _ _)

theorem prescribed_bound (hx : x ∈ subtourLP n) (hq : q.Full)
    (e) (he : e ∈ q.prescribedPool) : threshold ≤ Incidence.mass x q.U e := by
  rcases mem_union.mp he with h|h
  · obtain ⟨_,i,j,rfl,ho,J,hJ,hb,hu,hv⟩ := mem_filter.mp h
    obtain ⟨hh,hl,_⟩ := mem_filter.mp ho
    obtain ⟨_,_,hn,_,he,_⟩ := mem_filter.mp hh
    have hz := q.heavy_in_block hx hq q.blocks hJ hb hu hn he hl hv
    exact (floor_bound _).trans hz.le
  exact (mem_filter.mp h).2.2

theorem forced_bridge {p : Vec q.final.card} (h : SearchTree q.prescribedPool p H) :
    q.largeBridges ⊆ H := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨hf,hb,_⟩ := mem_filter.mp he
    have hn : i ≠ j := fun h => (q.mem_F.mp hf).ne (congrArg q.U h)
    have hr : (edgeGraph H).Reachable i j := by
      rw [h.complete]
      exact (edgeGraph_adj.mpr ⟨mem_union.mpr (.inr he),hn⟩).reachable
    by_contra hh
    apply isBridge_iff.mp hb
    refine hr.mono ?_
    intro a b ha
    refine deleteEdges_adj.mpr ⟨edgeGraph_mono (h.sub.trans q.prescribed_sub) ha,?_⟩
    intro he'
    have heq := Set.mem_singleton_iff.mp he'
    exact hh (heq ▸ (edgeGraph_adj.mp ha).1)

theorem prescribed_forest (hx : x ∈ subtourLP n) (hq : q.Full) (p : Vec q.final.card) :
    ∃ H, SearchTree q.prescribedPool p H ∧ q.largeBridges ⊆ H ∧
      H ⊆ q.F ∧ ∀ e ∈ H, threshold ≤ Incidence.mass x q.U e := by
  obtain ⟨H,hH⟩ := kruskal (q.prescribed_sub.trans q.F_sub) p
  exact ⟨H,hH,q.forced_bridge hH,hH.sub.trans q.prescribed_sub,
    fun e he => q.prescribed_bound hx hq _ (hH.sub he)⟩

end Reservations.Bands.Region.Schedule
