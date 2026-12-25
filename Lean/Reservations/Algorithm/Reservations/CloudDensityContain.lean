import Reservations.CloudDensityPool

/-! # Every solid selection lies in the full cycle support

An edge on a cycle can be omitted from some basis. Capturing full
nullity forces every omitted edge of every basis into the support. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search
open RecursiveTSP.Pricing Paths.Global
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V : Piece n}
  {H T S : Labels q.final.card} {e : Label q.final.card}
namespace CutPool
variable (C : q.CutPool J)

theorem included (hj : q.relevant J) : C.pool ⊆ (q.circuit J).pool := by
  intro e he
  let F := q.heavyPool J
  have hs : F ⊆ TSPGap.edgeFinset q.final.card :=
    inter_subset_right.trans ((q.block_sub J).trans q.F_sub)
  have hc : C.pool ⊆ F := C.sub
  have heq : (edgeGraph (F.erase e)).Reachable = (edgeGraph F).Reachable := by
    funext i j
    apply propext
    refine ⟨fun h => h.mono (edgeGraph_mono (erase_subset _ _)),fun h => ?_⟩
    refine propagate_reachable h ((edgeGraph (F.erase e)).Reachable i) (.refl _) ?_
    intro u v h' huv
    apply h'.trans
    by_cases eq : s(u,v) = e
    · subst e
      have h : ((edgeGraph C.pool).deleteEdges {s(u,v)}).Reachable u v :=
        by_contra fun hn => C.solid _ he (isBridge_iff.mpr hn)
      refine h.mono ?_
      intro a b ha
      obtain ⟨h₁,h₂⟩ := deleteEdges_adj.mp ha
      obtain ⟨h₃,h₄⟩ := edgeGraph_adj.mp h₁
      exact edgeGraph_adj.mpr ⟨mem_erase.mpr ⟨fun h => h₂ (Set.mem_singleton_iff.mpr h),hc h₃⟩,h₄⟩
    exact (edgeGraph_adj.mpr ⟨mem_erase.mpr ⟨eq,(edgeGraph_adj.mp huv).1⟩,huv.ne⟩).reachable
  obtain ⟨B,hB,_⟩ := Paths.Graphic.extend ((erase_subset e F).trans hs)
    (empty_subset _) (by rw [edgeGraph_empty]; exact isAcyclic_bot)
  have hb : Forest B F := ⟨hB.sub.trans (erase_subset _ _),hB.acyclic,hB.reach.trans heq⟩
  let P := q.circuit J
  have hF := P.in_region.trans q.F_sub
  have hi := rank_le hF (inter_subset_right (s₁:=B) (s₂:=P.pool))
    (isAcyclic_of_subset inter_subset_left hb.acyclic)
  have hcard : (B ∩ P.pool).card ≤ P.tree.card := Nat.cast_le (α:=ℝ) |>.mp
    (by linarith only [hi,P.basis.count hF])
  have h₁ := P.captures hj
  have h₂ := q.cycles_eq hj hb
  have sub : P.pool \ B ⊆ F \ B := sdiff_subset_sdiff P.sub Subset.rfl
  have h₃ := card_sdiff_add_card_eq_card hb.sub
  have h₄ := card_sdiff_add_card_inter P.pool B
  rw [inter_comm] at h₄
  change q.cycles J + B.card = F.card at h₂
  have same : P.pool \ B = F \ B := eq_of_subset_of_card_le sub (by omega)
  have miss : e ∈ F \ B := mem_sdiff.mpr ⟨hc he,fun h => (mem_erase.mp (hB.sub h)).1 rfl⟩
  rw [← same] at miss
  exact (mem_sdiff.mp miss).1

end CutPool
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.CutPool.included
