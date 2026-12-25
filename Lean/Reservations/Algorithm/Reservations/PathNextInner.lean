import Reservations.PathNextAttached

/-!
# §6.7. A pendant obstruction requires two failed inner bridges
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

theorem three_isolates : 3 ≤ (q.isolates J).card := by
  rw [← h.crowd_card]
  exact (card_le_card (show M.crowd W ⊆ M.owners from filter_subset _ _)).trans M.count

theorem missed_inside (he : e ∈ M.fiber U) : e ∈ q.innerMiss H T J := by
  have a := M.assigned he
  obtain ⟨he₁,he₂⟩ := mem_sdiff.mp a.edge
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨he₁,mem_filter.mpr ⟨M.path.base.sub he₁,?_⟩⟩,he₂⟩
  intro i hi
  have hv : q.U i ∈ Sym2.map q.U e := Sym2.mem_map.mpr ⟨i,hi,rfl⟩
  rw [a.labelEq,Sym2.mem_iff] at hv
  rcases hv with e|e
  · exact e.symm ▸ (mem_inter.mp h.regular).2
  exact e.symm ▸ h.ordinary_sides a.toArrowMiss.adj

theorem missed_pair : 2 ≤ (q.innerMiss H T J).card := by
  obtain ⟨e,f,ne,eq⟩ := M.pair h.host
  have sub : M.fiber U ⊆ q.innerMiss H T J := fun _ he => h.missed_inside he
  have he := card_le_card sub
  rwa [eq,card_pair ne] at he

theorem missed_four : 4 ≤ (H \ q.trialEdges T J).card := by
  have h₁ := M.lower
  have h₂ := card_pos.mpr (show M.doubles.Nonempty from ⟨U,h.host⟩)
  have h₃ := card_le_card (show M.senders W ⊆ M.singles from filter_subset _ _)
  rw [h.two] at h₃
  omega

theorem choices (hv : V ∈ M.senders W) :
    V ∈ J ∩ q.ordinary ∧ V ≠ U ∧ W ∈ q.neighbors V ∧
      ∃ Z ∈ q.isolates J, Z ≠ W ∧ Z ∈ q.neighbors V := by
  have h₀ := M.single_sub (mem_filter.mp hv).1
  obtain ⟨Z,hz,hn⟩ := M.stake_link h₀
  have he := (mem_filter.mp (M.senders_foreign h.host h.owns hv)).2
  exact ⟨M.sub h₀,fun e => (mem_sdiff.mp h.host).2 (e ▸ (mem_filter.mp hv).1),
    (mem_filter.mp hv).2,Z,(mem_filter.mp hz).1,fun e => he (e ▸ hz),hn⟩

end Pressed

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Pressed.missed_pair
