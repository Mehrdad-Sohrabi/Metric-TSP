import Reservations.PathForestInterior
import Reservations.PathBlockTrees

/-! # Transferring the forest tests to the final children -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}

theorem indexed_forest (ha : (edgeGraph H).IsAcyclic) : (q.indexed H).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro a b hab
  obtain ⟨i,j,rfl,rfl,hij⟩ := hab
  apply isBridge_iff.mpr
  intro h
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha hij)
  let M := (edgeGraph H).deleteEdges {s(i,j)}
  refine propagate_reachable h (fun v => ∀ u, q.U u = v → M.Reachable i u)
    (fun u hu => by rw [q.U_inj hu]) ?_ j rfl
  intro a b ha' h' v hv
  obtain ⟨he,hd⟩ := deleteEdges_adj.mp h'
  obtain ⟨u,w,hu,hw,hew⟩ := he
  have : w = v := q.U_inj (hw.trans hv.symm)
  subst w
  refine (ha' u hu).trans (show M.Adj u v from deleteEdges_adj.mpr ⟨hew,?_⟩).reachable
  intro hf
  apply hd
  rw [Set.mem_singleton_iff,← hu,← hv]
  exact congrArg (Sym2.map q.U) (Set.mem_singleton_iff.mp hf)

theorem indexed_le (hs : H ⊆ q.F) : q.indexed H ≤ R.graph := by
  rintro a b ⟨i,j,rfl,rfl,hij⟩
  exact q.mem_F.mp (hs (edgeGraph_adj.mp hij).1)

theorem block_spanning (hj : J ∈ q.blocks.blocks) (h : Forest H (q.blockEdges J)) :
    connectedOn (q.indexed H) J := by
  intro u hu v hv
  refine propagate_reachable (q.block_connected hj _ hu _ hv)
    (fun t => (Exposure.remaining (q.indexed H) J).Reachable u t) (.refl _) ?_
  intro a b ha hab
  apply ha.trans
  obtain ⟨i,j,rfl,rfl,he⟩ := hab.1
  apply q.block_reach h.sub
  rw [h.reach]
  exact he.reachable

theorem local_test (hj : J ∈ q.cyclic) (h : Forest H (q.blockEdges J))
    {U V : Piece n} (hu : FullAt R.graph (q.indexed H) J U)
    (hv : FullAt R.graph (q.indexed H) J V) (he : (q.indexed H).Adj U V) :
    (∃ S, Interior R.graph (q.indexed H) J U V S ∧ Testable R.graph (q.indexed H) J U V S) ∨
    (∃ S, Interior R.graph (q.indexed H) J V U S ∧ Testable R.graph (q.indexed H) J V U S) :=
  hu.test_pair hv (mem_filter.mp hj).2 (q.indexed_le (h.sub.trans (q.block_sub J)))
    (q.block_spanning (mem_filter.mp hj).1 h) (q.indexed_forest h.acyclic) he

theorem local_third (hj : J ∈ q.cyclic) (h : Forest H (q.blockEdges J))
    {W : Finset (Piece n)} {p z : Piece n → Piece n}
    (a : Candidates R.graph (q.indexed H) J W p z) (r : Piece n → ℝ) :
    ∃ U ⊆ W, Sparse R.graph U ∧ (∑ u ∈ W, r u) ≤ 3*∑ u ∈ U, r u ∧
      ∀ f : Piece n → Prop, Survives R.graph (q.indexed H) J U p z f →
        ∀ i ∈ J, ∀ j ∈ J, f i = f j :=
  a.choose_third (mem_filter.mp hj).2 (q.indexed_le (h.sub.trans (q.block_sub J)))
    (q.block_spanning (mem_filter.mp hj).1 h) r

end Reservations.Bands.Region.Schedule
