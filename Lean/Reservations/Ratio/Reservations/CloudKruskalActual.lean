import Reservations.CloudKruskalPaid
import Reservations.PathTodayActiveStrings
import Reservations.PathDoubleExchange
import Reservations.PathAdvanceBranchPaid

/-! # Applying the fundamental-path credit to the branch assignment -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}
open Paths.Search
open Paths.Polygon.Problem (ρ rho_nn)
variable {Q : Book q.F q.U}

theorem rimPairs_exists (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : q.relevant J) (hord : SearchTree (q.heavyPool J) (q.endPrice Q J) H) :
    Nonempty (q.RimPairs Q J H) := by
  have h := q.first_search Q hx hq hord
  refine rimPairs_of_exchange hx hq hj hord ?_
  intro e he p hp sep
  have rep := h.1.replace (inter_subset_right.trans ((q.block_sub J).trans q.F_sub)) he hp sep
  refine ⟨rep,?_⟩
  have hit : e ∈ (q.circuit J).pool \ insert p (H.erase e) := by
    rw [((q.circuit J).restriction hj rep).2]
    refine mem_sdiff.mpr ⟨h.1.sub he,?_⟩
    intro eh
    rcases mem_insert.mp eh with eq|bad
    · exact (mem_sdiff.mp hp).2 (eq ▸ he)
    exact (mem_erase.mp bad).1 rfl
  exact (mem_sdiff.mp hit).1

namespace BranchBatch
variable (M : q.BranchBatch H T J)

def tagged := M.owners.biUnion M.exceptional

theorem tagged_sub : M.tagged ⊆ H \ q.trialEdges T J := by
  intro e he
  obtain ⟨_,_,hm⟩ := mem_biUnion.mp he
  exact (mem_filter.mp (mem_filter.mp hm).1).1

theorem tagged_total : (M.tagged.card:ℝ) = ∑ U ∈ M.owners, ((M.exceptional U).card:ℝ) := by
  have hd : (M.owners : Set (Piece n)).PairwiseDisjoint M.exceptional := by
    intro U _ V _ ne
    exact disjoint_left.mpr fun e he he' => ne
      ((mem_filter.mp (mem_filter.mp he).1).2.symm.trans (mem_filter.mp (mem_filter.mp he').1).2)
  rw [tagged,card_biUnion hd,Nat.cast_sum]

theorem funded_tags (hx : x ∈ subtourLP n) (hq : q.Full)
    (hord : SearchTree (q.heavyPool J) (q.endPrice Q J) H) :
    (Column.f:ℝ)*(∑ e ∈ M.tagged, q.cycleRate Q J e) ≤
      ρ*(Column.f:ℝ)*q.baseCount H J + ∑ p ∈ q.heavyPool J \ H, Q.available x p := by
  obtain ⟨b⟩ := rimPairs_exists hx hq M.path.rel hord
  let E := (q.mainEndsJ H T J).image Prod.fst
  have es : E ⊆ J := by
    intro V hv
    obtain ⟨⟨U,W⟩,hw,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp (q.mainContact_of_mainEnds hw).1).1
  have e : E.card ≤ 2*((q.heavyClasses H J).card-1) := card_image_le.trans
    (BranchForest.mainEnds_le M.path.keeps M.path.rel.1 M.path.base M.path.tree
      (q.classes_positive M.path.rel.2.1 H))
  refine b.funded (K:=q.referralsAt H T J) hx hq M.path.rel M.path.base es e ?_ ?_
    (fun V hv => M.path.referrals_at hv) M.path.terminal_count
  · intro e he
    obtain ⟨_,_,h⟩ := mem_biUnion.mp he
    exact (M.assigned (mem_filter.mp h).1).referred (mem_filter.mp h).2
  intro V _
  rw [referralsAt]
  split
  · exact Subset.rfl
  exact empty_subset _

theorem funded_floor (D : q.OrientedBlock J H T) (G : Edges n)
    (l : Label q.final.card → Label n)
    (hx : x ∈ subtourLP n) (hq : q.Full)
    (hord : SearchTree (q.heavyPool J) (q.endPrice Q J) H) :
    (∑ e ∈ H, Q.correction x e (l e)) + D.preSaving G Q l +
      ρ*(Column.f:ℝ)*((∑ U ∈ M.owners, ((M.exceptional U).card:ℝ)) - q.baseCount H J) ≤
    ρ*(∑ e ∈ H, q.cycleFloor J M.tagged e) + ∑ p ∈ q.heavyPool J \ H, Q.available x p := by
  have h := D.floor_total G Q l hx hq M.path.base.sub M.path.keeps M.tagged_sub
  rw [M.tagged_total] at h
  linarith only [h,M.funded_tags hx hq hord]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.funded_floor
