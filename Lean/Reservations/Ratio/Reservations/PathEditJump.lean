import Reservations.PathEditResolve

/-!
# Locating the shortest bypass on the original price graph

Give this edge its specific interval label and keep both endpoints.
The same jump supplies the parity count and the charge for the edit.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {H : Labels q.final.card}
  {U p t : Piece n} {l : Label q.final.card → Label n}

structure EditJump (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n))
    (U : Piece n) where
  route : Shortest R.graph (q.indexed H) J U
  jump : q.Jump H J U
  pair : jump.link ∈ betweenEdges route.a route.b

theorem price_jump {A B : Piece n} (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t)
    (ha : A ∈ J.erase U) (hb : B ∈ J.erase U) (he : R.graph.Adj A B)
    (sep : ¬ (remaining (q.indexed H) (J.erase U)).Reachable A B) :
    ∃ z : q.Jump H J U, z.link ∈ betweenEdges A B := by
  obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ tree.member (mem_erase.mp ha).2)
  obtain ⟨j,rfl⟩ := q.U_onto (q.blocks.sub _ tree.member (mem_erase.mp hb).2)
  obtain ⟨z,hz⟩ := he.2
  obtain ⟨hz,hm⟩ := mem_inter.mp hz
  refine ⟨⟨⟨z,⟨_,ha,_,hb,he.ne,hz⟩,?_,?_⟩,s(i,j),
    q.block_mem.mpr ⟨q.mem_F.mpr he,(mem_erase.mp ha).2,(mem_erase.mp hb).2⟩,hz,?_⟩,hz⟩
  · have hcost : c z < d.s (R.level+1) := (mem_filter.mp hm).2
    rw [d.succ,Bands.factor] at hcost
    exact hcost.le
  · intro C l hL hh h0 h1
    have connect := fun {X Y} hr => q.rest_agree hL hh h0 (V := X) (W := Y) hr
    have h := (hh _ (mem_erase.mp ha).2).equal (hh _ (mem_erase.mp hb).2) hz h1
    have both : See C p = See C t := by
      rcases a.either tree.connect ha with h₂|h₂ <;> rcases a.either tree.connect hb with h₃|h₃
      · exact (sep (h₂.symm.trans h₃)).elim
      · exact (connect h₂).trans (h.trans (connect h₃).symm)
      · exact (connect h₃).trans (h.symm.trans (connect h₂).symm)
      exact (sep (h₂.symm.trans h₃)).elim
    have same (v : Piece n) (h' : v ∈ J.erase U) : See C p = See C v :=
      (a.either tree.connect h').elim (fun h => connect h) (fun h => both.trans (connect h))
    exact fun v hv w hw => (same _ hv).symm.trans (same _ hw)
  intro hr
  have h' := q.block_reach ((filter_subset _ _).trans tree.forest.sub)
    (show (edgeGraph (q.restEdges H U)).Reachable i j from hr)
  exact sep (h'.mono (q.rest_smaller U))

theorem min_jump (hj : J ∈ q.cyclic) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t) : Nonempty (q.EditJump H J U) := by
  obtain ⟨V,hv,W,hw,he,hvp,hwt⟩ := q.bypass_exists hj tree a
  have sep : ¬(remaining (q.indexed H) (J.erase U)).Reachable V W :=
    fun h => a.separated (hvp.trans (h.trans hwt.symm))
  obtain ⟨s⟩ := shortest_exists tree.connect hv hw he sep
  obtain ⟨z,hz⟩ := q.price_jump tree a s.left s.right s.link s.split
  exact ⟨s,z,hz⟩

namespace EditJump
variable {q} (z : q.EditJump H J U)

def mask (p t : Piece n) : Finset (Piece n) := {p,t,z.route.a,z.route.b}

theorem mask_small (p t) : (z.mask p t).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

end EditJump
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.min_jump
