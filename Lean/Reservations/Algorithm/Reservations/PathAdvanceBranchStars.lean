import Reservations.PathAdvanceBranchRank
import Reservations.PathAdvanceBranchTickets
import Reservations.PathAdvanceTurnStar

/-!
# Extending a star forest one isolate at a time

The stars use only unmarked isolates and ordinary centers. None
of their labels coincides with a direct edge of a mark.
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
variable {S : Labels q.final.card}

theorem ticket_stars (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card)
    (p : Piece n → Piece n) (hp : ∀ V, p V ∈ J ∩ q.ordinary)
    (hi : I ⊆ q.isolates J)
    (g : Setting (q.blockEdges J) H S (q.directEdges H J))
    (free : ∀ V ∈ I, ∀ Z, ¬(q.indexed (H ∪ S)).Adj V Z) :
    1.25*(∑ U ∈ q.marked J, q.height J U) +
      (∑ e ∈ S, leafTicket (Incidence.mass x q.U e)) +
      (∑ V ∈ I, leafTicket (q.bond q.F (p V) V)) ≤
    (∑ e ∈ T \ H, q.cap e) + q.directBudget J +
      0.365*((q.spare H J:ℝ)+(q.heavyClasses H J).card - 1) := by
  have hb := (mem_filter.mp hj.1).1
  induction I using Finset.induction_on generalizing S with
  | empty =>
    rw [sum_empty,add_zero]
    refine reserve_integral hx hq hj hh ht hm g _ (fun e _ => leafTicket_le ?_)
      (fun e _ => min_le_left _ _)
    induction e using Sym2.ind
    exact pairSum_nonneg hx.1 _ _
  | @insert V I vn ih =>
    have vi := mem_insert_self V I
    have rem := subset_insert V I
    obtain ⟨uj,uo⟩ := mem_inter.mp (hp V)
    have ne (W) (hw : W ∈ I) : W ≠ p V := fun eq =>
      (mem_sdiff.mp (mem_filter.mp (hi (rem hw))).1).2 (eq.symm ▸ uo)
    have ready (W) (hw : W ∈ I) := free W (rem hw)
    rw [sum_insert vn,bond]
    split
    next edge =>
      have hv := (mem_sdiff.mp (mem_filter.mp (hi vi)).1).1
      have uv := q.strand_at (q.blocks.sub _ hb uj) (q.blocks.sub _ hb hv)
      obtain ⟨miss,sub',acyc⟩ := add_fresh_end hb g.both g.stars uj hv
        (q.indexed_le Subset.rfl edge) (.inr (free V vi))
      have newH : H ∪ insert (q.strand (p V) V) S = insert (q.strand (p V) V) (H ∪ S) := by
        ext e
        simp only [mem_union,mem_insert]
        tauto
      have gg : Setting (q.blockEdges J) H (insert (q.strand (p V) V) S) (q.directEdges H J) := by
        refine ⟨g.graph,?_,?_,?_,?_⟩
        · rw [newH]
          exact union_subset (insert_subset sub' g.both) g.direct
        · refine disjoint_left.mpr fun e he he' => ?_
          rcases mem_insert.mp he' with rfl|h
          · exact miss (mem_union_left _ he)
          exact disjoint_left.mp g.distinct he h
        · rw [newH]
          refine disjoint_left.mpr fun e he he' => ?_
          rcases mem_insert.mp he with rfl|h
          · obtain ⟨_,_,U,hu,W,_,no,eq⟩ := mem_filter.mp he'
            rcases Sym2.eq_iff.mp (uv.symm.trans eq) with h|h
            · exact (mem_sdiff.mp (q.mark_terminal_base J hu)).2 (h.1 ▸ uo)
            exact no (h.1 ▸ uo)
          exact disjoint_left.mp g.separate h he'
        rwa [newH]
      have ext := ih (rem.trans hi) gg (by
        rw [newH]
        exact fun W hw => fresh_after_insert hb uj hv (ready W hw) (ne W hw)
          (fun eq => vn (eq ▸ hw)))
      rw [sum_insert (show q.strand (p V) V ∉ S from fun h => miss (mem_union_right _ h)),
        q.oriented_mass uv] at ext
      linarith only [ext]
    rw [show leafTicket 0 = 0 by norm_num [leafTicket],zero_add]
    exact ih (rem.trans hi) g ready

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.ticket_stars
