import Reservations.PathAdvancePairReserve
import Reservations.PathAdvancePairExtra
import Reservations.PathAdvanceEndAccounts

/-! # Eliminating the undiscounted acyclic case of §6 -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace BranchBatch.TracePlan
variable {B : q.BlockTrees} {N : q.BranchBatch (B.heavy J) T J} (C : N.TracePlan)

theorem pair_payment (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (ha : q.spare (B.heavy J) J = 0) (hk : (q.heavyClasses (B.heavy J) J).card = 2) :
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J ≤
    B.completionCap J + q.directBudget J + 0.22012 + C.lossReserve + C.unusedTurns := by
  have pool := C.loss_reserve zero hx hq
  have free := C.unused_nn hx hq
  have base := C.pair_base hx hq many ha hk
  have low := isolate_height hx hq N.path.rel
  rcases (q.isolates J ∩ q.marked J).eq_empty_or_nonempty with empty | hi
  · rw [empty,sum_empty] at base
    by_cases tight : C.unusedTurns < 0.00955
    · by_cases stack : C.stackedEnds
      · obtain ⟨U,hu,_,hit⟩ := stack
        obtain ⟨V,hv,rfl⟩ := mem_image.mp hit
        linarith only [pool,C.pair_extra hx hq many ha hk empty hv hu tight]
      have high := C.high_reserve zero hx hq tight stack
      have general := C.end_forest hx hq many
      rw [ha,Int.cast_zero,empty,sum_empty] at general
      linarith only [base,general,high,free,pool]
    linarith only [base,pool,tight]
  have h : (1:ℝ) ≤ ((q.isolates J ∩ q.marked J).card:ℝ) := by
    exact_mod_cast (show 1 ≤ (q.isolates J ∩ q.marked J).card from card_pos.mpr hi)
  linarith only [h,low,base,pool,free]

end BranchBatch.TracePlan
namespace PriceRun
open Step Residual Route Paths.Search
variable {B : q.BlockTrees} {D : q.PriceSeed} (P : PriceRun D B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem pair_gap (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (ha : q.spare (B.heavy J) J = 0) (hk : (q.heavyClasses (B.heavy J) J).card = 2) :
    P.localGap A G J ≤ 0.117*((P.discounted J).card:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  obtain ⟨C⟩ := N.has_trace
  have pool : (∑ V ∈ J \ q.isolates J, unitVa x V) ≤ q.bridgeCreditAt J := by
    rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨hj,zero⟩)]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ hv _ =>
      q.unitVa_nn_at hx (q.blocks.sub _ hb hv)
  have rate := C.marked_rates zero hx hq
  have ledger := P.discount_ledger A G N hx hq hs hsat
  rw [ha,Int.cast_zero,hk,Nat.cast_ofNat] at rate ledger
  linarith only [rate,ledger,pool,C.pair_payment zero hx hq many ha hk]

theorem acyclic_gap (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card) :
    P.localGap A G J ≤ 0.117*((P.discounted J).card:ℝ) := by
  have spare := q.spare_nn hj.1 (B.basis J (mem_filter.mp hj.1).1) (q.relevant_two hj)
  by_cases pair : q.spare (B.heavy J) J = 0 ∧ (q.heavyClasses (B.heavy J) J).card = 2
  · exact P.pair_gap A G hx hq hs hsat hj zero many pair.1 pair.2
  have non := card_le_card (sdiff_subset_sdiff (q.mark_terminal_base J)
    (show q.isolates J ⊆ q.isolates J from Subset.rfl))
  have sub : q.isolates J ⊆ q.terminals J := filter_subset _ _
  rw [card_sdiff_of_subset sub] at non
  have lim := card_le_card sub
  have arith : (25832:ℤ) + 7651*(q.marked J \ q.isolates J).card ≤
       31461*q.spare (B.heavy J) J + 23922*(q.heavyClasses (B.heavy J) J).card := by
    unfold Schedule.spare at *
    omega
  have upper := (Int.cast_le (R:=ℝ)).mpr arith
  push_cast at upper
  linarith only [upper,P.end_ledger A G hx hq hs hsat hj zero many,
    Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.pair_gap
#print axioms Reservations.Bands.Region.Schedule.PriceRun.acyclic_gap
