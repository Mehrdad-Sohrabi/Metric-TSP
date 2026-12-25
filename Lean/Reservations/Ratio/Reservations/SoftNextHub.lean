import Reservations.SoftNextCentral

/-! # No new tree contacts at ordinary vertices next to a central isolate -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}
variable {X : Piece n} {A : Finset (Piece n)}
namespace CentralBlock
variable (g : q.CentralBlock J X)
include g

theorem arm_for (hA : A ∈ q.strings J) : ∃ p r, q.Arm J A p r := by
  obtain ⟨a,b,_,eq⟩ := q.string_ends g.rel.1 (q.relevant_two g.rel) hA
  obtain ⟨hu,hp,he⟩ := directed_mem.mp (show a ∈ q.ends J A by rw [eq];simp)
  exact ⟨a.2,arm_of_end g.rel hA hp hu he⟩

theorem local_reach (hh : Forest H (q.heavyPool J)) (hu : u ∈ J ∩ q.ordinary)
    (hv : v ∈ J) (edge : R.graph.Adj u v) : (remaining (q.indexed H) J).Reachable u v := by
  let D := cluster (core R.graph J) (J ∩ q.ordinary) u
  have ha : D ∈ q.strings J := mem_image_of_mem _ hu
  have hu' : u ∈ D := cluster_self _ hu
  obtain ⟨p,r,f⟩ := g.arm_for ha
  have inside (y) (hy : y ∈ D) : (remaining (q.indexed H) J).Reachable u y := by
    refine propagate_reachable (component_connected ha _ hu' _ hy)
      (fun v => (remaining (q.indexed H) J).Reachable u v) (.refl _) ?_
    intro x y h e
    exact h.trans (q.basis_join hh g.rel.1 (f.sub e.2.1) (f.ordinary e.2.1)
      (mem_usable.mpr ⟨f.sub e.2.2,e.1⟩))
  rcases mem_union.mp (g.contained f hu' hv edge) with h|h
  · exact inside _ h
  have h' : ∃ x ∈ D, (core R.graph J).Adj x v := by
    rcases mem_insert.mp h with he|he
    · rw [he];exact f.start
    rw [mem_singleton.mp he];exact f.finish
  obtain ⟨x,hx,E⟩ := h'
  exact (inside x hx).trans (q.basis_join hh g.rel.1 (f.sub hx) (f.ordinary hx)
    (mem_usable.mpr ⟨hv,E⟩))

theorem unchanged (hh : Forest H (q.heavyPool J)) (t : Forest T (q.blockEdges J))
    (keep : H ⊆ T) (hu : u ∈ J ∩ q.ordinary) (hv : v ∈ J)
    (adj : (q.indexed T).Adj u v) : (q.indexed H).Adj u v := by
  have hJ := q.blocks.sub J (mem_filter.mp g.rel.1).1
  have hr := g.local_reach hh hu hv (q.indexed_le (t.sub.trans (q.block_sub _)) adj)
  obtain ⟨i,j,rfl,rfl,ha⟩ := adj
  have h₁ : (edgeGraph H).Reachable i j :=
    q.indexed_reach.mpr (hr.mono (remaining_mono _ hJ))
  have he : s(i,j) ∈ H := by
    by_contra hn
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp t.acyclic ha)
    refine h₁.mono ?_
    intro x y h
    refine deleteEdges_adj.mpr ⟨edgeGraph_mono keep h,?_⟩
    intro ht'
    exact hn ((Set.mem_singleton_iff.mp ht') ▸ (edgeGraph_adj.mp h).1)
  exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,ha.ne⟩)

theorem no_inner (hh : Forest H (q.heavyPool J)) (t : Forest T (q.blockEdges J))
    (keep : H ⊆ T) : (q.innerMiss H T J).card = 0 := by
  refine Nat.eq_zero_of_le_zero ((inner_le_flags g.rel.1 hh t keep).trans ?_)
  refine le_of_eq (sum_eq_zero fun U hu => ?_)
  have le : q.valence T U ≤ q.valence H U := by
    rw [q.neighbor_valence t.sub,q.neighbor_valence (hh.sub.trans inter_subset_right)]
    refine card_le_card fun V hv => ?_
    obtain ⟨hV,edge⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hV,g.unchanged hh t keep hu hV edge⟩
  rw [flags,ite_eq_right (fun c => le.not_gt (c.2.resolve_left
    (not_not.mpr (mem_inter.mp hu).2))),card_empty]

end CentralBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.CentralBlock.no_inner
