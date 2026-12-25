import Reservations.PathNextMiddle

/-!
# §6.7. The exceptional isolate is a leaf attached directly to its owner
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace MissBatch
open Paths.Price (eps z₀ X₀)
variable (M : q.MissBatch H T J)

namespace Pressed
variable {M} (h : M.Pressed U W)
include h

theorem pendant (hv : V ∈ J.erase U)
    (hr : (remaining (q.indexed T) (J.erase U)).Reachable V W) : V = W := by
  have h₀ := (mem_filter.mp h.owns).2
  by_cases hm : V ∈ q.isolates J
  · have hv' : V ∈ q.stake H T J U := mem_filter.mpr ⟨hm,
      fun X hx he r => h₀ X hx he (r.trans hr)⟩
    rwa [h.sole,mem_singleton] at hv'
  have hc := M.path.heavy_connected h.regular (mem_erase.mp hv).2 hm
  obtain ⟨X,hx,he,r⟩ := neighbor_of_reachable (q.indexed H) J hv hc.symm
  exact (h₀ X (mem_inter.mpr ⟨(mem_erase.mp hx).2,h.ordinary_sides he⟩) he
    ((r.symm.mono (Residual.remaining_le (q.indexed_mono M.path.keeps) _)).trans hr)).elim

theorem terminal_mem : W ∈ J.erase U := mem_erase.mpr ⟨(q.neighbors_mem h.linked).2.ne.symm,
  (mem_sdiff.mp (mem_filter.mp h.terminal).1).1⟩

theorem attached : (q.indexed T).Adj U W := by
  have hc := q.block_spanning (mem_filter.mp M.path.g.rel.1).1 M.path.tree
  obtain ⟨V,hv,he,r⟩ := neighbor_of_reachable (q.indexed T) J h.terminal_mem
    (hc W (mem_erase.mp h.terminal_mem).2 U (mem_inter.mp h.regular).1)
  exact h.pendant hv r.symm ▸ he

theorem leaf : Residual.LeafAt (q.indexed T) J W U := by
  intro V hv he
  by_contra ne
  have hv' := mem_erase.mpr ⟨ne,hv⟩
  have hr : (remaining (q.indexed T) (J.erase U)).Adj V W := ⟨he.symm,hv',h.terminal_mem⟩
  exact he.ne.symm (h.pendant hv' hr.reachable)

theorem only_chord (hv : V ∈ q.neighbors U) (hn : V ∉ usable R.graph J U) :
    V = W := by
  obtain ⟨e,f,hef,hp⟩ := M.pair h.host
  have a := M.assigned (show e ∈ M.fiber U by rw [hp];simp)
  have b := M.assigned (show f ∈ M.fiber U by rw [hp];simp)
  have hi := a.toArrowMiss.only_isolates b.toArrowMiss hef hv
  rw [a.toArrowMiss.full_pair b.toArrowMiss hef,mem_insert,mem_singleton,not_or] at hn
  have hv' := a.both b hef ((mem_insert.mp ((mem_insert.mp hi).resolve_left hn.1)).resolve_left hn.2) hv
  rwa [h.sole,mem_singleton] at hv'

theorem interior_misses :
    ∃ e f, e ≠ f ∧ M.fiber U = {e,f} ∧
      M.tip e ∈ q.ordinary ∧ M.tip f ∈ q.ordinary := by
  obtain ⟨e,f,hef,hp⟩ := M.pair h.host
  have a := M.assigned (show e ∈ M.fiber U by rw [hp];simp)
  have b := M.assigned (show f ∈ M.fiber U by rw [hp];simp)
  exact ⟨e,f,hef,hp,h.ordinary_sides a.toArrowMiss.adj,h.ordinary_sides b.toArrowMiss.adj⟩

end Pressed

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Pressed.attached
