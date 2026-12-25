import Reservations.PathNextExposed

/-!
# §6.7. No isolate can receive more than two outside charges

Every owner has its own chord to a pendant terminal. Owners charging
a different isolate can use that common isolate to connect to each
other after deleting any one such owner and its private chord end.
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
variable (M : q.MissBatch H T J)

def crowd (W) := M.owners.filter fun U => W ∈ q.neighbors U
def foreign (W) := (M.crowd W).filter fun U => W ∉ q.stake H T J U

theorem stake_link (hu : U ∈ M.owners) :
    ∃ Z ∈ q.stake H T J U, Z ∈ q.neighbors U := by
  obtain ⟨e,he⟩ := (mem_filter.mp hu).2
  exact (M.assigned he).stake_chord

theorem foreign_le (hw : W ∈ q.isolates J) : (M.foreign W).card ≤ 2 := by
  have sub : M.foreign W ⊆ J ∩ q.ordinary :=
    ((filter_subset _ _).trans (filter_subset _ _)).trans M.sub
  refine M.path.exposed_le sub ?_
  intro U hu
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  obtain ⟨Z,hz,hzu⟩ := M.stake_link (mem_filter.mp hu).1
  have hz' := (mem_filter.mp hz).1
  have hzo := (mem_sdiff.mp (mem_filter.mp hz').1).2
  obtain ⟨hwj,hwo⟩ := mem_sdiff.mp (mem_filter.mp hw).1
  have hwu : W ≠ U := fun eq => hwo (eq.symm ▸ (mem_inter.mp (M.sub (mem_filter.mp hu).1)).2)
  have hwz : W ≠ Z := fun eq => hn (eq.symm ▸ hz)
  have hW := mem_erase.mpr ⟨hwz,mem_erase.mpr ⟨hwu,hwj⟩⟩
  have step (V) (hv : V ∈ (M.foreign W).erase U) :
      (remaining R.graph ((J.erase U).erase Z)).Adj V W := by
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    obtain ⟨hv',hvo⟩ := mem_inter.mp (sub hv)
    have hV := (mem_filter.mp (mem_filter.mp hv).1).2
    exact ⟨(q.neighbors_mem hV).2,
      mem_erase.mpr ⟨fun e => hzo (e ▸ hvo),mem_erase.mpr ⟨hne,hv'⟩⟩,hW⟩
  exact ⟨Z,hz',hzu,fun _ hv _ hy => (step _ hv).reachable.trans (step _ hy).symm.reachable⟩

theorem crowd_le (hw : W ∈ q.isolates J) : (M.crowd W).card ≤ 3 := by
  have hs : M.foreign W ⊆ M.crowd W := filter_subset _ _
  have h : (M.crowd W \ M.foreign W).card ≤ 1 := by
    refine card_le_one.mpr fun U hu V hv => ?_
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    obtain ⟨hv,hn'⟩ := mem_sdiff.mp hv
    have hw₁ : W ∈ q.stake H T J U := by_contra fun hh => hn (mem_filter.mpr ⟨hu,hh⟩)
    have hw₂ : W ∈ q.stake H T J V := by_contra fun hh => hn' (mem_filter.mpr ⟨hv,hh⟩)
    by_contra hne
    exact disjoint_left.mp (M.path.stake_disjoint (M.sub (mem_filter.mp hu).1)
      (M.sub (mem_filter.mp hv).1) hne) hw₁ hw₂
  have h₁ := card_sdiff_add_card_eq_card hs
  have h₂ := M.foreign_le hw
  omega

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.crowd_le
