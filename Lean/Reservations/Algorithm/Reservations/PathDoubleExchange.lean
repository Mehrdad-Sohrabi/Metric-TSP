import Reservations.PathParallelRefund

/-!
# Section 6.7, single exchanges across the fundamental cut

Every terminal edge on the fundamental cycle can be exchanged for
the skipped edge without dropping a locked ordinary link.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192

theorem Paths.Graphic.Forest.replace {m : ℕ} {H F : Labels m} {e p : Label m}
    (h : Forest H F) (hf : F ⊆ TSPGap.edgeFinset m) (he : e ∈ H) (hp : p ∈ F \ H)
    (hn : ¬Paths.Search.joined (H.erase e) p) :
    Forest (insert p (H.erase e)) F := by
  have hs : insert p (H.erase e) ⊆ F :=
    insert_subset (mem_sdiff.mp hp).1 ((erase_subset _ _).trans h.sub)
  have ac : (edgeGraph (insert p (H.erase e))).IsAcyclic := by
    induction p using Sym2.ind with
    | _ i j =>
      have ha := isAcyclic_of_subset (erase_subset e H) h.acyclic
      have hm : ¬(edgeGraph (H.erase e)).Reachable i j := hn
      refine IsAcyclic.anti ?_ (ha.sup_edge_of_not_reachable hm)
      intro u v huv
      obtain ⟨h₁,h₂⟩ := edgeGraph_adj.mp huv
      rw [sup_adj,edge_adj]
      rcases mem_insert.mp h₁ with eq|ht
      · exact Or.inr ⟨Sym2.eq_iff.mp eq,h₂⟩
      exact Or.inl (edgeGraph_adj.mpr ⟨ht,h₂⟩)
  obtain ⟨B,hB,hk⟩ := Paths.Graphic.extend hf hs ac
  have hc : B.card ≤ (insert p (H.erase e)).card := by
    rw [hB.equal_card h hf,card_insert_of_notMem (fun hh =>
      (mem_sdiff.mp hp).2 (mem_erase.mp hh).2),card_erase_of_mem he]
    have := card_pos.mpr (show H.Nonempty from ⟨_,he⟩)
    omega
  rw [eq_of_subset_of_card_le hk hc]
  exact hB

namespace Bands.Region.Schedule.BlockTrees
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees}
  {e p : Label q.final.card}

theorem single_refund (hj : J ∈ q.blocks.blocks) (he : e ∈ B.heavy J)
    (hp : p ∈ q.heavyPool J \ B.heavy J) (hi : e ∉ q.insideLinks J)
    (hn : ¬Paths.Search.joined ((B.heavy J).erase e) p) :
    (1-q.cap e) - (1-q.cap p) ≤ B.refund J := by
  have hf := (B.basis J hj).replace (inter_subset_right.trans
    ((q.block_sub J).trans q.F_sub)) he hp hn
  have hs : B.locked J ⊆ insert p ((B.heavy J).erase e) :=
    fun f hh => mem_insert_of_mem (mem_erase.mpr
      ⟨fun eq => hi (eq ▸ (mem_inter.mp hh).2),(mem_inter.mp hh).1⟩)
  have h := B.optimize.choose_spec.exchanged hj hf hs
  rw [sum_insert (fun hh => (mem_sdiff.mp hp).2 (mem_erase.mp hh).2)] at h
  rw [refund,prescribedLoss,← add_sum_erase _ (fun f => 1-q.cap f) he]
  linarith only [h]

end Bands.Region.Schedule.BlockTrees
end Reservations
#print axioms Reservations.Bands.Region.Schedule.BlockTrees.single_refund
