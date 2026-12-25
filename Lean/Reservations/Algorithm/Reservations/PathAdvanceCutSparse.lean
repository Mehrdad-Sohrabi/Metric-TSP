import Reservations.PathAdvanceCutStructure
import Reservations.PathAdvanceBranchSparse

/-!
# Sparse marks and low-degree splits

Each claimant costs .213, while each isolate has an allowance of .160.
Four times this allowance covers three claimants. The cut-vertex count
therefore settles every high-degree split except for the share already
charged to spare terminals and extra heavy classes.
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

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)



theorem sparse_cut_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card) :
    P.localGap A G J + 0.21725*(q.spare (B.heavy J) J:ℝ) +
      0.00025*((q.isolates J).card:ℝ) ≤
      0.05325*((q.lowCuts J).card:ℝ) +
      0.3165*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.418*(q.cycles J:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch

  have count : 4*(N.claimants.card:ℝ) + 6 ≤
      3*((q.terminals J).card:ℝ) + (q.lowCuts J).card := by
    have h := N.claim_split
    have m := q.relevant_two hj
    by_cases ne : (q.splitIsolates J).Nonempty
    · have := split_limit ne
      exact_mod_cast (show 4*N.claimants.card + 6 ≤
        3*(q.terminals J).card + (q.lowCuts J).card by omega)
    have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
    exact_mod_cast (show 4*N.claimants.card + 6 ≤
      3*(q.terminals J).card + (q.lowCuts J).card by omega)
  have first := P.branch_net A G N hx hq hs hsat
  have second := N.ticket_rates hx hq
  have third := N.ticket_forest hx hq hm
  unfold spare at first second third ⊢
  push_cast at first second third ⊢
  linarith only [first,second,third,count,mul_nonneg qe_nonneg (q.hard_nn hx J),
    q.bridgeCreditAt_nn hx hj.1,mul_nonneg tariff_values.2.1 (N.free_nn hx)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.sparse_cut_limit
