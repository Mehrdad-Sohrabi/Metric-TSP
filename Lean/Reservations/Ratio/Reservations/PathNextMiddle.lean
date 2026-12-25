import Reservations.PathNextPressure

/-!
# §6.7. With two outside senders the paired owner is interior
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

theorem home : U ∈ M.owners := M.double_sub h.host
theorem regular : U ∈ J ∩ q.ordinary := M.sub h.home
theorem owns : W ∈ q.stake H T J U := by rw [h.sole];simp
theorem linked : W ∈ q.neighbors U := by
  obtain ⟨Z,hz,he⟩ := M.stake_link h.home
  rw [h.sole,mem_singleton] at hz
  exact hz ▸ he

theorem crowd_card : (M.crowd W).card = 3 := by
  have sub : insert U (M.senders W) ⊆ M.crowd W :=
    insert_subset (mem_filter.mpr ⟨h.home,h.linked⟩) M.senders_crowd
  have hn : U ∉ M.senders W := fun he => (mem_sdiff.mp h.host).2 (mem_filter.mp he).1
  have hh := card_le_card sub
  rw [card_insert_of_notMem hn,h.two] at hh
  exact le_antisymm (M.crowd_le h.terminal) hh

theorem away (hv : V ∈ M.crowd W) (ne : V ≠ U) : q.Exposed J (M.crowd W) V := by
  have hv' := (mem_filter.mp hv).1
  obtain ⟨Z,hz,hzu⟩ := M.stake_link hv'
  have hz' := (mem_filter.mp hz).1
  have hzo := (mem_sdiff.mp (mem_filter.mp hz').1).2
  obtain ⟨hwj,hwo⟩ := mem_sdiff.mp (mem_filter.mp h.terminal).1
  have hwv : W ≠ V := fun eq => hwo (eq.symm ▸ (mem_inter.mp (M.sub hv')).2)
  have hwz : W ≠ Z := fun eq => disjoint_left.mp
    (M.path.stake_disjoint (M.sub hv') h.regular ne) hz (eq ▸ h.owns)
  have hW := mem_erase.mpr ⟨hwz,mem_erase.mpr ⟨hwv,hwj⟩⟩
  have step (X) (hx : X ∈ (M.crowd W).erase V) :
      (remaining R.graph ((J.erase V).erase Z)).Adj X W := by
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    obtain ⟨hx',hn⟩ := mem_filter.mp hx
    obtain ⟨hX,hxo⟩ := mem_inter.mp (M.sub hx')
    exact ⟨(q.neighbors_mem hn).2,
      mem_erase.mpr ⟨fun e => hzo (e ▸ hxo),mem_erase.mpr ⟨hne,hX⟩⟩,hW⟩
  exact ⟨Z,hz',hzu,fun _ hx _ hy => (step _ hx).reachable.trans (step _ hy).symm.reachable⟩

theorem ordinary_sides (ha : (q.indexed H).Adj U X) : X ∈ q.ordinary := by
  by_contra no
  obtain ⟨Y,a,_⟩ := M.path.other h.regular ha
  have ho := (mem_sdiff.mp (mem_filter.mp h.terminal).1).2
  have sub : (J ∩ q.ordinary).erase U ⊆ (J.erase U).erase W := by
    intro V hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    obtain ⟨hv',hvo⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨fun e => ho (e ▸ hvo),mem_erase.mpr ⟨hne,hv'⟩⟩
  have step (V) (hv : V ∈ (M.crowd W).erase U) :
      (remaining R.graph ((J.erase U).erase W)).Reachable V Y := by
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    have hv' := M.sub (mem_filter.mp hv).1
    obtain ⟨Z,hz,he,hr⟩ := neighbor_of_reachable (core R.graph J) (J ∩ q.ordinary)
      (mem_erase.mpr ⟨hne,hv'⟩)
      (component_connected M.path.ordinary_string _ hv' _ h.regular)
    obtain ⟨hz',hzo⟩ := mem_inter.mp (mem_erase.mp hz).2
    have hZ : Z ∈ usable R.graph J U := mem_usable.mpr ⟨hz',he⟩
    rw [a.full,mem_insert,mem_singleton] at hZ
    have eq := hZ.resolve_left (fun e => no (e ▸ hzo))
    exact eq ▸ hr.mono ((Residual.remaining_le core_le _).trans (remaining_mono _ sub))
  have h₂ : (M.crowd W).card ≤ 2 := by
    refine M.path.exposed_le ((filter_subset _ _).trans M.sub) ?_
    intro V hv
    by_cases eq : V = U
    · subst V
      exact ⟨W,h.terminal,h.linked,fun _ hX _ hY => (step _ hX).trans (step _ hY).symm⟩
    exact h.away hv eq
  have := h.crowd_card
  omega

end Pressed

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Pressed.ordinary_sides
