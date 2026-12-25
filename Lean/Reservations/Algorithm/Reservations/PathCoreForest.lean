import Reservations.PathLocalRank

/-!
# A heavy basis inside a cyclic block
Any basis of the heavy edges contracts their components. Before the
height filtration starts, every edge retained at this stage already
has an ordinary endpoint.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Graphic
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H B : Labels q.final.card} {J : Finset (Piece n)}
  {U V : Piece n} {i j : Fin q.final.card}

def heavyPool (J : Finset (Piece n)) := q.heavyEdges ∩ q.blockEdges J
def counted (J : Finset (Piece n)) (t : ℝ) := (q.marked J).filter fun U => t ≤ q.height J U
def uncounted (J : Finset (Piece n)) (t : ℝ) := q.terminals J \ q.counted J t

theorem uncounted_sub (J : Finset (Piece n)) (t : ℝ) :
    q.uncounted J t ⊆ J := sdiff_subset.trans sdiff_subset

theorem ordinary_out (J : Finset (Piece n)) (t : ℝ) (hu : U ∈ q.ordinary) :
    U ∉ q.uncounted J t := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hu

theorem basis (J : Finset (Piece n)) :
    ∃ H, Forest H (q.heavyPool J) := by
  have hf : q.heavyPool J ⊆ TSPGap.edgeFinset q.final.card :=
    inter_subset_right.trans ((q.block_sub _).trans q.F_sub)
  obtain ⟨H,hH,_⟩ := extend hf (empty_subset _)
    (by rw [edgeGraph_empty]; exact isAcyclic_bot)
  exact ⟨H,hH⟩

theorem block_reach (he : H ⊆ q.blockEdges J) (hr : (edgeGraph H).Reachable i j) :
    (Exposure.remaining (q.indexed H) J).Reachable (q.U i) (q.U j) := by
  refine (q.indexed_reach.mp hr).mono ?_
  exact fun a b h => ⟨h.1,q.indexed_local he h.1⟩

theorem basis_join (hh : Forest H (q.heavyPool J)) (hj : J ∈ q.cyclic)
    (hu : U ∈ J) (ho : U ∈ q.ordinary) (hv : V ∈ usable R.graph J U) :
    (Exposure.remaining (q.indexed H) J).Reachable U V := by
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  obtain ⟨hvJ,ha,_⟩ := mem_usable.mp hv
  obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ hj hu)
  obtain ⟨j,rfl⟩ := q.U_onto (q.blocks.sub _ hj hvJ)
  have hf := q.mem_F.mpr ha
  have he : s(i,j) ∈ q.heavyPool J := by
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨hf,i,j,rfl,ho,J,hj,hb,hu,hv⟩,
      mem_filter.mpr ⟨hf,?_⟩⟩
    intro k hk
    rcases Sym2.mem_iff.mp hk with rfl|rfl
    · exact hu
    exact hvJ
  apply q.block_reach (hh.sub.trans inter_subset_right)
  rw [hh.reach]
  exact (edgeGraph_adj.mpr ⟨he,fun h => ha.ne (congrArg q.U h)⟩).reachable

theorem basis_touches (hh : Forest H (q.heavyPool J)) (he : (q.indexed H).Adj U V) :
    U ∈ q.ordinary ∨ V ∈ q.ordinary := by
  obtain ⟨i,j,rfl,rfl,he⟩ := he
  have h := (mem_inter.mp (hh.sub (edgeGraph_adj.mp he).1)).1
  obtain ⟨_,u,v,h',ho,_⟩ := mem_filter.mp h
  rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ho
  exact .inr ho

theorem indexed_union (he : (q.indexed (H ∪ B)).Adj U V) :
    (q.indexed H).Adj U V ∨ (q.indexed B).Adj U V := by
  obtain ⟨i,j,rfl,rfl,h⟩ := he
  rw [indexed_adj,indexed_adj]
  obtain ⟨h,hn⟩ := edgeGraph_adj.mp h
  exact (mem_union.mp h).imp (fun h => edgeGraph_adj.mpr ⟨h,hn⟩)
    (fun h => edgeGraph_adj.mpr ⟨h,hn⟩)

end Reservations.Bands.Region.Schedule
