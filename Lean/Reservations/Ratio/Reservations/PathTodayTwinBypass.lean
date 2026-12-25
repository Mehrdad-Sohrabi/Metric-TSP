import Reservations.PathTodayTwinChord

/-!
# §6.7. Terminal paths avoiding a specified far endpoint

After deleting one nonisolated terminal, all isolates still connect
to the opposite one along terminal vertices. We retain this avoidance
property when relating the two neighbours of an ordinary vertex.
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

namespace TwoPoles
variable (h : q.TwoPoles J)
include h
theorem via_erase (hw : W ∈ q.isolates J) (hv : V ∈ q.twoTerminals J)
    (hz : Z ∈ q.twoTerminals J) (ne : Z ≠ V) :
    (remaining R.graph ((q.terminals J).erase Z)).Reachable W V := by
  have hw' := (mem_filter.mp hw).1
  have hz' := (mem_sdiff.mp (mem_twoTerminals hz)).1
  have hv' := (mem_sdiff.mp (mem_twoTerminals hv)).1
  have he := (mem_filter.mp h.rel.1).2.core_biconnected.erase Z hz' W
    (mem_erase.mpr ⟨fun he => (mem_sdiff.mp hz).2 (he ▸ hw),(mem_sdiff.mp hw').1⟩)
    V (mem_erase.mpr ⟨ne.symm,hv'⟩)
  let M := remaining R.graph ((q.terminals J).erase Z)
  have path := propagate_reachable he (fun Y => M.Reachable W V ∨
    Y ∈ q.isolates J ∧ M.Reachable W Y) (.inr ⟨hw,.refl _⟩)
  have goal : M.Reachable W V ∨ V ∈ q.isolates J ∧ M.Reachable W V := by
    refine path ?_
    intro A B ha hB
    rcases ha with done|⟨ha,hwa⟩
    · exact .inl done
    have hb : B ∈ q.terminals J := mem_sdiff.mpr ⟨(mem_erase.mp hB.2.2).2,
      disjoint_left.mp (mem_filter.mp ha).2 (mem_usable.mpr ⟨(mem_erase.mp hB.2.2).2,hB.1⟩)⟩
    have hwb := hwa.trans (Adj.reachable (show M.Adj A B from
      ⟨hB.1.1,mem_erase.mpr ⟨(mem_erase.mp hB.2.1).1,(mem_filter.mp ha).1⟩,
        mem_erase.mpr ⟨(mem_erase.mp hB.2.2).1,hb⟩⟩))
    by_cases hi : B ∈ q.isolates J
    · exact .inr ⟨hi,hwb⟩
    exact .inl ((h.distinct hz (mem_sdiff.mpr ⟨hb,hi⟩) hv (mem_erase.mp hB.2.2).1
      ne.symm) ▸ hwb)
  exact goal.elim id And.right

theorem another (hx : X ∈ q.twoTerminals J) : ∃ Y ∈ q.twoTerminals J, Y ≠ X := by
  obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < ((q.twoTerminals J).erase X).card from by
    rw [card_erase_of_mem hx,h.two]; decide)
  exact ⟨Y,(mem_erase.mp hy).2,(mem_erase.mp hy).1⟩

theorem isolate_path (ho : U ∈ q.ordinary) (hz : Z ∉ q.isolates J)
    (hx : X ∈ q.twoTerminals J) (hzx : Z ≠ X) (hw : W ∈ q.isolates J) :
    (remaining R.graph ((J.erase U).erase Z)).Reachable W X := by
  obtain ⟨Y,hy,hyx⟩ := h.another hx
  refine (h.via_erase hw hx hy hyx).mono (remaining_mono _ ?_)
  intro A ha
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  refine mem_erase.mpr ⟨?_,mem_erase.mpr
    ⟨fun he => (mem_sdiff.mp ha).2 (he.symm ▸ ho),(mem_sdiff.mp ha).1⟩⟩
  intro eq
  subst A
  exact hne (h.distinct hx (mem_sdiff.mpr ⟨ha,hz⟩) hy hzx hyx)

theorem pole_path (ho : U ∈ q.ordinary) (hz : Z ∉ q.isolates J)
    (hx : X ∈ q.twoTerminals J) (hzx : Z ≠ X) (hv : V ∈ q.terminals J) (hvz : V ≠ Z) :
    (remaining R.graph ((J.erase U).erase Z)).Reachable X V := by
  by_cases hi : V ∈ q.isolates J
  · exact (h.isolate_path ho hz hx hzx hi).symm
  obtain ⟨W,hw⟩ := card_pos.mp (show 0 < (q.isolates J).card from lt_of_lt_of_le
    (by decide : 0 < 2) h.many)
  exact (h.isolate_path ho hz hx hzx hw).symm.trans
    (h.isolate_path ho hz (mem_sdiff.mpr ⟨hv,hi⟩) hvz.symm hw)
end TwoPoles
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoPoles.pole_path
