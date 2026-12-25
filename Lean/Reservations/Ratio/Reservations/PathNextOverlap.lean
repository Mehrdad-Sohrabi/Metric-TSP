import Reservations.PathNextCrowd

/-!
# §6.7. Open intervals cover an ordinary vertex at most twice

The side of a chord opposite its tip is closed until the owner.
A common interior vertex joins the owners through owner-free vertices.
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

namespace MissBatch.Intervals
variable {M : q.MissBatch H T J} (A : M.Intervals)

theorem interior_route (hu : U ∈ M.singles) (hw : W ∈ A.inside U) :
    (remaining R.graph (A.support U)).Reachable W U := by
  have s := A.segment U hu
  have hj := M.path.g.rel.1
  have hu' := (mem_inter.mp (M.sub (M.single_sub hu))).1
  have hw' := (mem_inter.mp (s.inside hw)).1
  have r := (mem_filter.mp hj).2.erase _ s.tip _
    (mem_erase.mpr ⟨fun e => s.right (e ▸ hw),hw'⟩) _ (mem_erase.mpr ⟨s.different,hu'⟩)
  let G := remaining R.graph (A.support U)
  have h : G.Reachable W U ∨ U ∈ A.inside U ∧ G.Reachable W U := by
    refine propagate_reachable r (fun V => G.Reachable W U ∨ V ∈ A.inside U ∧ G.Reachable W V)
      (.inr ⟨hw,.refl _⟩) ?_
    intro V Y ih he
    rcases ih with h|⟨hv,hr⟩
    · exact .inl h
    have hn : Y ∈ q.neighbors V := mem_filter.mpr ⟨q.blocks.sub _ (mem_filter.mp hj).1
      (mem_erase.mp he.2.2).2,he.1⟩
    have step (hy : Y ∈ A.support U) : G.Reachable W Y :=
      hr.trans (Adj.reachable (show G.Adj V Y from ⟨he.1,mem_insert_of_mem hv,hy⟩))
    rcases mem_insert.mp (s.closed V hv hn) with rfl|h'
    · exact .inl (step (mem_insert_self _ _))
    have hy := (mem_insert.mp h').resolve_left (mem_erase.mp he.2.2).1
    exact .inr ⟨hy,step (mem_insert_of_mem hy)⟩
  exact h.resolve_right fun hh => s.left hh.1

def passing (W) := M.singles.filter fun U => W ∈ A.inside U

theorem passing_le (W) : (A.passing W).card ≤ 2 := by
  have sub : A.passing W ⊆ J ∩ q.ordinary :=
    (filter_subset _ _).trans (M.single_sub.trans M.sub)
  refine M.path.exposed_le sub ?_
  intro U hu
  have hu' := M.single_sub (mem_filter.mp hu).1
  obtain ⟨Z,hz,hzu⟩ := M.stake_link hu'
  have hz' := (mem_filter.mp hz).1
  have hzo := (mem_sdiff.mp (mem_filter.mp hz').1).2
  have step (V) (hv : V ∈ (A.passing W).erase U) :
      (remaining R.graph ((J.erase U).erase Z)).Reachable W V := by
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    obtain ⟨hv',hw⟩ := mem_filter.mp hv
    refine (A.interior_route hv' hw).mono (remaining_mono _ ?_)
    intro Y hy
    obtain ⟨hy',hyo⟩ := mem_inter.mp (A.support_sub hv' hy)
    refine mem_erase.mpr ⟨fun e => hzo (e ▸ hyo),mem_erase.mpr ⟨?_,hy'⟩⟩
    rcases mem_insert.mp hy with rfl|h
    · exact hne
    exact fun e => (mem_sdiff.mp (A.inside_free hv' h)).2 (e.symm ▸ hu')
  exact ⟨Z,hz',hzu,fun _ hv _ hy => (step _ hv).symm.trans (step _ hy)⟩

end MissBatch.Intervals
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.passing_le
