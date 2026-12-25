import Reservations.PathRegionalPremium
import Reservations.PathStage

/-!
# Section 6.4, the prescribed forest and the omitted adjacencies

Adding the large bridges to the prescribed heavy bases preserves
acyclicity. Every omitted heavy adjacency is inside a contraction
of these bases, so its search connection price vanishes.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.BlockTrees
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing SimpleGraph
open Paths.Polygon.Problem Paths.Search
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} (B : q.BlockTrees) {i j : Fin q.final.card}
  {L : Labels q.final.card} {e : Label q.final.card}

theorem heavy_reach (he : s(i,j) ∈ q.heavyEdges) :
    (edgeGraph B.fixed).Reachable i j := by
  have hn : i ≠ j := fun h => (q.mem_F.mp (mem_filter.mp he).1).ne (congrArg q.U h)
  rw [← q.pool_union] at he
  obtain ⟨J,hj,he⟩ := mem_biUnion.mp he
  have hr : (edgeGraph (B.heavy J)).Reachable i j := by
    rw [(B.basis _ hj).reach]
    exact (edgeGraph_adj.mpr ⟨he,hn⟩).reachable
  exact hr.mono (edgeGraph_mono (B.fixed_partial hj))

theorem bridge_mandatory (hs : L ⊆ q.F) (he : s(i,j) ∈ q.largeBridges)
    (hr : (edgeGraph L).Reachable i j) : s(i,j) ∈ L := by
  by_contra hh
  apply isBridge_iff.mp (mem_filter.mp he).2.1
  refine hr.mono ?_
  intro a b ha
  refine deleteEdges_adj.mpr ⟨edgeGraph_mono hs ha,?_⟩
  intro he'
  exact hh (Set.mem_singleton_iff.mp he' ▸ (edgeGraph_adj.mp ha).1)

theorem bridges_covered : q.largeBridges ⊆ B.all := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    refine bridge_mandatory B.sub he ?_
    rw [B.reach]
    have hf := (mem_filter.mp he).1
    exact (edgeGraph_adj.mpr ⟨hf,fun h => (q.mem_F.mp hf).ne (congrArg q.U h)⟩).reachable

def prescribed := B.fixed ∪ q.largeBridges

theorem prescribed_acyclic : (edgeGraph B.prescribed).IsAcyclic :=
  isAcyclic_of_subset (union_subset B.fixed_sub B.bridges_covered) B.forest.acyclic

theorem prescribed_supported : B.prescribed ⊆ q.prescribedPool :=
  union_subset_union B.fixed_supported Subset.rfl

theorem omitted_eq : q.prescribedPool \ B.prescribed = q.heavyEdges \ B.fixed := by
  ext e
  rw [mem_sdiff,mem_sdiff,prescribedPool,prescribed,mem_union,mem_union]
  refine ⟨fun h => ⟨h.1.resolve_right (not_or.mp h.2).2,(not_or.mp h.2).1⟩,
    fun h => ⟨.inl h.1,not_or.mpr ⟨h.2,?_⟩⟩⟩
  induction e using Sym2.ind with
  | _ i j =>
    exact fun he => h.2 (bridge_mandatory (B.fixed_sub.trans B.sub) he (B.heavy_reach h.1))

variable (Q : Book q.F q.U) {stop : ℝ} (g : Prices q.F (Q.rate B.prescribed stop) stop)

theorem heavy_free (he : e ∈ q.heavyEdges) : g.connection e = 0 := by
  induction e using Sym2.ind with
  | _ i j =>
    refine Eq.trans ?_ (g.self j)
    refine propagate_reachable (B.heavy_reach he)
      (fun k => g.connection s(i,j) = g.connection s(k,j)) rfl ?_
    intro a b ha hab
    have h := (edgeGraph_adj.mp hab).1
    exact ha.trans (g.contracted (B.sub (B.fixed_sub h)) (ite_eq_left (mem_union_left _ h)) j)

theorem search_refund (hx : x ∈ subtourLP n) :
    (∑ e ∈ q.F \ B.prescribed, Incidence.mass x q.U e * g.connection e) +
    (∑ e ∈ q.F \ q.prescribedPool, Incidence.mass x q.U e * Q.discount g e) +
    (∑ e ∈ q.heavyEdges \ B.fixed, Q.available x e) + (∑ e ∈ B.prescribed, Q.available x e) ≤
      ∑ e ∈ q.F, Q.available x e := by
  have heq : (∑ e ∈ q.F \ q.prescribedPool, Incidence.mass x q.U e * g.connection e) =
      ∑ e ∈ q.F \ B.prescribed, Incidence.mass x q.U e * g.connection e := by
    refine sum_subset (sdiff_subset_sdiff Subset.rfl B.prescribed_supported) ?_
    intro e he hn
    have hs : e ∈ q.prescribedPool \ B.prescribed := mem_sdiff.mpr
      ⟨by_contra (fun h => hn (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,h⟩)), (mem_sdiff.mp he).2⟩
    rw [B.omitted_eq] at hs
    rw [B.heavy_free Q g (mem_sdiff.mp hs).1,mul_zero]
  have h := sum_le_sum (s := q.F \ q.prescribedPool)
    (fun e he => Q.adjacency_discount g hx (mem_sdiff.mp he).1)
  rw [sum_add_distrib,heq,sum_sdiff_eq_sub (f := Q.available x) q.prescribed_sub] at h
  rw [← B.omitted_eq,sum_sdiff_eq_sub B.prescribed_supported]
  linarith only [h]

end Reservations.Bands.Region.Schedule.BlockTrees
