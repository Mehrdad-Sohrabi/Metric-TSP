import Reservations.PathAdvanceSeriesRestore

/-! # Discounted edges against terminal component count

Remove ordinary vertices in a leaf order of the tree restricted to them.
Each discounted edge is present at exactly one removal. Restoring that
vertex merges two components, by the separating chord property. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
variable {I E : Finset (Piece n)} {D : Labels q.final.card}

private theorem restore_count (hj : J ∈ q.cyclic) (t : Forest T (q.blockEdges J))
    (keep : q.heavyPool J ⊆ T) (sub : D ⊆ T \ q.heavyPool J)
    (skip : E ⊆ q.terminals J) (inside : I ⊆ J ∩ q.ordinary) :
    (clusters (retainedCore (core R.graph J) E) J).card + (q.portion D I).card ≤
    (clusters (retainedCore (core R.graph J) E) (J \ I)).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|live
    · have null : q.portion D ∅ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        induction e using Sym2.ind with
        | _ i j => exact notMem_empty _ (q.block_mem.mp (mem_inter.mp he).2).2.1
      rw [null,card_empty,add_zero,sdiff_empty]
    have fin := (inside.trans inter_subset_left).trans (q.blocks.sub _ (mem_filter.mp hj).1)
    obtain ⟨U,hu,leaf⟩ := portion_leaf t fin live
    have not_u : U ∉ E := fun h => (mem_sdiff.mp (skip h)).2 (mem_inter.mp (inside hu)).2
    have step := restore_discount hj t keep sub inside hu leaf not_u
    have prior := ih _ (erase_ssubset hu) ((erase_subset U I).trans inside)
    rw [←portion_erase q D I U,←add_assoc]
    exact (Nat.add_le_add_right prior _).trans step

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)

theorem discount_clusters (hs : S.Ordinary) (hj : q.relevant J) (zero : q.cycles J = 0)
    (o : q.Orientation (B.heavy J) J) (w : ℝ) :
    (clusters (q.indexed (B.heavy J ∪ o.edges w)) J).card + (P.discounted J).card ≤
    (clusters (retainedCore (core R.graph J) (q.uncounted J w)) (q.terminals J)).card := by
  have hb := (mem_filter.mp hj.1).1
  have b := B.basis J hb
  have t := q.portion_forest ⟨P.search.sub,P.search.forest,P.search.complete⟩ hb
  have fixed := B.fixed_on (show B.fixed ⊆ P.tree from subset_union_left.trans P.contains) hb
  have eq : B.heavy J = q.heavyPool J := by
    have a := q.cycles_eq hj b
    rw [zero,zero_add] at a
    exact eq_of_subset_of_card_le b.sub a.ge
  have sub := P.discount_in hb
  rw [eq] at fixed sub
  have all : q.portion (P.discounted J) (J ∩ q.ordinary) = P.discounted J := by
    refine inter_eq_left.mpr fun e he => ?_
    have hh := mem_inter.mp he
    have good := mem_filter.mp hh.2
    exact mem_filter.mpr ⟨good.1,fun i hi => mem_inter.mpr
      ⟨good.2 i hi,P.discount_ordinary hs hh.1 i hi⟩⟩
  have away : J \ (J ∩ q.ordinary) = q.terminals J := by
    ext U
    simp only [terminals,mem_inter,mem_sdiff]
    tauto
  have count := restore_count hj.1 t fixed sub
    (show q.uncounted J w ⊆ q.terminals J from sdiff_subset)
    (show J ∩ q.ordinary ⊆ J ∩ q.ordinary from Subset.rfl)
  rw [all,away] at count
  exact (Nat.add_le_add_right (retained_count (o.retained b hj.1 w)) _).trans count

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.discount_clusters
