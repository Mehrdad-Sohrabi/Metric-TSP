import Reservations.CloudEndBonusCore
import Reservations.PathAdvancePairReserve

/-! # Ordinary neighbors credited to marked ends

A source whose trace is clear cannot abut two terminal ends if there
is a third nonisolated terminal in the block. Indeed, the route to that
third terminal would have to enter and leave one of the two ends by
distinct heavy edges. The boundary rule forbids this.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J E F : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card}

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)

theorem one_terminal_neighbor (many : 3 ≤ (q.twoTerminals J).card)
    (hu : U ∈ M.traceSingles) (hw : W ∈ q.twoTerminals J) (hv : V ∈ q.twoTerminals J)
    (uw : W ∈ usable R.graph J U) (uv : V ∈ usable R.graph J U) : W = V := by
  have claim := M.trace_sub hu
  have clean := M.clean_claim claim
  have uj := (mem_sdiff.mp (M.claimant_away claim)).1
  have strict : ({W,V} : Finset (Piece n)).card < (q.twoTerminals J).card :=
    lt_of_le_of_lt card_le_two many
  obtain ⟨Z,hz,other⟩ := exists_mem_notMem_of_card_lt_card strict
  simp only [mem_insert,mem_singleton,not_or] at other
  have zj := (mem_sdiff.mp (mem_sdiff.mp hz).1).1
  have zu : Z ∈ J.erase U := mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp (mem_sdiff.mp hz).1).2 (eq.symm ▸ clean.1),zj⟩
  refine bonus_leaf_pair (H:=q.indexed H) (T:=q.indexed T)
    (q.ordinary_degree (mem_filter.mp M.path.rel.1).1 uj clean.1) uw uv zu other.1 other.2
    (M.path.tree_connected Z zj U uj) ?_ ?_
  · intro X ux r
    have edge := M.path.nonisolate_link (M.claimant_away claim) clean.2 ux (mem_sdiff.mp hz).2 r
    exact ⟨edge,q.basis_core M.path.rel.1 M.path.base edge⟩
  intro X choice edge Y yj xy ry
  have xt : X ∈ q.twoTerminals J := choice.elim (fun e => e.symm ▸ hw) (fun e => e.symm ▸ hv)
  have xj : X ∈ J \ q.isolates J := mem_sdiff.mpr
    ⟨(mem_sdiff.mp (mem_sdiff.mp xt).1).1,(mem_sdiff.mp xt).2⟩
  have xu := q.basis_core M.path.rel.1 M.path.base edge
  obtain ⟨leaf,free⟩ := M.tip_leaf claim (M.trace_clear hu) xj (mem_usable.mp xu).2.1
    edge (mem_sdiff.mp (mem_sdiff.mp xt).1).2
  have heavy := M.path.nonisolate_link xj free xy (mem_sdiff.mp hz).2 ry
  have hit : Y ∈ J.filter ((q.indexed H).Adj X) := mem_filter.mpr ⟨yj,heavy⟩
  rw [leaf.2] at hit
  exact mem_singleton.mp hit

def boosters := A.skipped \ A.reversals.image A.peer

def bonusEnds (E : Finset (Piece n)) := E ∩ A.boosters.image A.peer

theorem bonus_choice (hE : E ⊆ q.marked J \ q.isolates J) :
    ∃ p : Piece n → Piece n, (∀ W ∈ E, p W ∈ usable R.graph J W ∧ p W ∈ q.ordinary) ∧
      (∀ W ∈ A.bonusEnds E, p W ∈ A.boosters ∧ A.peer (p W) = W) := by
  have choice (W) (hw : W ∈ E) :
      ∃ U, (U ∈ usable R.graph J W ∧ U ∈ q.ordinary) ∧
        (W ∈ A.bonusEnds E → U ∈ A.boosters ∧ A.peer U = W) := by
    by_cases good : W ∈ A.bonusEnds E
    · obtain ⟨U,hu,rfl⟩ := mem_image.mp (mem_inter.mp good).2
      have a := A.picked (mem_sdiff.mp (mem_sdiff.mp hu).1).1
      exact ⟨U,⟨usable_symm (mem_inter.mp a.owner).1 a.usable_link,(mem_inter.mp a.owner).2⟩,
        fun _ => ⟨hu,rfl⟩⟩
    obtain ⟨U,hu⟩ := end_first (hE hw)
    exact ⟨U,hu,fun h => (good h).elim⟩
  choose! p hp using choice
  exact ⟨p,fun W hw => (hp W hw).1,fun W hw => (hp W (mem_inter.mp hw).1).2 hw⟩

theorem mark_two (hE : E ⊆ q.marked J \ q.isolates J) : E ⊆ q.twoTerminals J := by
  intro W hw
  obtain ⟨hm,hi⟩ := mem_sdiff.mp (hE hw)
  exact mem_sdiff.mpr ⟨q.mark_terminal_base J hm,hi⟩

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.one_terminal_neighbor
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.bonus_choice
