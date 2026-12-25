import Reservations.PathAdvanceFlipBill

/-!
# Counting the reverse estimates not needed

Terminal peers are leaves, so at most one link points to each.
An ordinary peer excluded from reversal is a visible claimant and
accounts for at most two links.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)

def skipped := M.traceSingles \ A.reversals

theorem skipped_maps (hu : U ∈ A.skipped) :
    A.peer U ∈ q.twoTerminals J ∪ M.visibleStops := by
  obtain ⟨us,no⟩ := mem_sdiff.mp hu
  by_cases xo : A.peer U ∈ q.ordinary
  · exact mem_union_right _ (by
      by_contra outside
      exact no (mem_filter.mpr ⟨us,xo,outside⟩))
  obtain ⟨xj,xi⟩ := mem_sdiff.mp (A.peer_away us)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xj,xo⟩,xi⟩)

theorem terminal_fiber (hz : Z ∈ q.twoTerminals J) :
    (A.skipped.filter (fun U => A.peer U = Z)).card ≤ 1 := by
  refine card_le_one.mpr fun U hu V hv => ?_
  obtain ⟨uh,uz⟩ := mem_filter.mp hu
  obtain ⟨vh,vz⟩ := mem_filter.mp hv
  have us := (mem_sdiff.mp uh).1
  have vs := (mem_sdiff.mp vh).1
  have no : A.peer U ∉ q.ordinary := fun h => (mem_sdiff.mp (mem_sdiff.mp hz).1).2 (uz ▸ h)
  have leaf := ((A.good U us).2.resolve_left no).1
  have key : A.peer V = A.peer U := vz.trans uz.symm
  have adj : (q.indexed H).Adj (A.peer U) V := by rw [← key]; exact (A.picked vs).adj.symm
  have mem : V ∈ J.filter ((q.indexed H).Adj (M.tip (A.link U))) :=
    mem_filter.mpr ⟨(mem_inter.mp (A.picked vs).owner).1,adj⟩
  rw [leaf.2] at mem
  exact (mem_singleton.mp mem).symm

theorem visible_fiber (hz : Z ∈ M.visibleStops) :
    (A.skipped.filter (fun U => A.peer U = Z)).card ≤ 1 := by
  have claim := (mem_filter.mp hz).1
  obtain ⟨zj,zo⟩ := mem_inter.mp (M.claimant_sub claim)
  obtain ⟨_,f,hf,_⟩ := mem_filter.mp claim
  have deg := q.ordinary_degree (mem_filter.mp M.path.rel.1).1 zj zo
  have drop := card_erase_of_mem (M.assigned hf).usable_link
  rw [deg] at drop
  have small : ((usable R.graph J Z).erase (M.tip f)).card ≤ 1 := drop.le
  refine le_trans ?_ small
  apply card_le_card
  intro U hu
  obtain ⟨mem,eq⟩ := mem_filter.mp hu
  have us := (mem_sdiff.mp mem).1
  have a := A.picked us
  have h : f ∈ M.fiber (A.peer U) := by rw [eq]; exact hf
  refine mem_erase.mpr ⟨Ne.symm (A.opposite_tip us h),?_⟩
  rw [← eq]
  exact usable_symm (mem_inter.mp a.owner).1 a.usable_link

theorem skipped_count :
    A.skipped.card ≤ (q.twoTerminals J).card + M.visibleStops.card := by
  have hd : Disjoint (q.twoTerminals J) M.visibleStops := by
    exact disjoint_left.mpr fun _ ht hc => (mem_sdiff.mp (mem_sdiff.mp ht).1).2
      (M.clean_claim (mem_filter.mp hc).1).1
  have h := sum_fiberwise_of_maps_to (g:=A.peer) (fun _ hu => A.skipped_maps hu)
    (fun _ => 1 : Piece n → ℕ)
  simp only [sum_const,smul_eq_mul,mul_one] at h
  rw [sum_union hd] at h
  rw [← h]
  have a := sum_le_sum (s:=q.twoTerminals J) fun _ hz => A.terminal_fiber hz
  have b := sum_le_sum (s:=M.visibleStops) fun _ hz => A.visible_fiber hz
  simpa only [sum_const,smul_eq_mul,mul_one] using Nat.add_le_add a b

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.skipped_count
