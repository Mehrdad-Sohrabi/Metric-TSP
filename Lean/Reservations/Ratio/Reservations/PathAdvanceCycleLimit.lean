import Reservations.PathAdvanceCycleReferrals
import Reservations.PathAdvanceCutUnits

/-!
# A bound independent of the heavy cycle rank

Use at most .9485 per nontrivial heavy class and .05325 per
low-degree cut. The dense case uses a fixed choice between the two
direct attachment estimates. In the sparse case the cut incidence
estimate absorbs all the high-degree cuts.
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

theorem dense_cycle_choice {p k t m : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) (ht : p+2*k ≤ t)
    (hm : m ≤ t) (ne : t ≠ p+2) (dense : t ≤ m+1) :
    106*(p:ℝ) + 2*(specialFee t m p:ℝ) + 410*((t-m:ℕ):ℝ) ≤
      326*((t:ℝ)-p-2*k) + 434*((k:ℝ)-1) + 633*(k:ℝ) ∨
    1460 + 400*((t-m:ℕ):ℝ) + 724*((k:ℝ)-1) ≤
      302*(p:ℝ) + 326*((t:ℝ)-p-2*k) + 633*(k:ℝ) := by
  have a : 106*p + 2*specialFee t m p + 410*(t-m) ≤ 326*(t-p-2*k) + 434*(k-1) + 633*k ∨
      1460 + 400*(t-m) + 724*(k-1) ≤ 302*p + 326*(t-p-2*k) + 633*k := by
    unfold specialFee
    split <;> omega
  have lim : 106*(p:ℝ) + 2*(specialFee t m p:ℝ) + 410*((t-m:ℕ):ℝ) ≤
      326*((t-p-2*k:ℕ):ℝ) + 434*((k-1:ℕ):ℝ) + 633*(k:ℝ) ∨
      1460 + 400*((t-m:ℕ):ℝ) + 724*((k-1:ℕ):ℝ) ≤
      302*(p:ℝ) + 326*((t-p-2*k:ℕ):ℝ) + 633*(k:ℝ) := by exact_mod_cast a
  rw [Nat.cast_sub (by omega : 2*k ≤ t-p),Nat.cast_sub (by omega : p ≤ t),Nat.cast_sub hk] at lim
  push_cast at lim
  exact lim

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem cycle_sparse (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card) :
    P.localGap A G J + 0.00325*(q.spare (B.heavy J) J:ℝ) +
      0.00025*((q.isolates J).card:ℝ) + 0.0003*(q.cycles J:ℝ) + 0.3165 ≤
      0.05325*((q.lowCuts J).card:ℝ) +
      0.9485*((q.heavyClasses (B.heavy J) J).card:ℝ) := by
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
  have first := P.cycle_net A G N hx hq hs hsat
  have second := N.all_ticket_rates hx hq
  have third := N.ticket_forest hx hq hm
  unfold spare at first second third ⊢
  push_cast at first second third ⊢

  linarith only [first,second,third,count]

theorem cycle_dense (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (hp : 2 ≤ (q.isolates J).card)
    (ne : (q.terminals J).card ≠ (q.isolates J).card + 2)
    (dense : (q.terminals J).card ≤ (q.marked J).card + 1) :
    P.localGap A G J + 0.0003*(q.cycles J:ℝ) ≤
      0.9485*((q.heavyClasses (B.heavy J) J).card:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  have hk := q.classes_positive hj.2.1 (B.heavy J)

  have ht : (q.isolates J).card + 2*(q.heavyClasses (B.heavy J) J).card ≤
      (q.terminals J).card := by
    have := q.classes_bound hj.1 b.base (q.relevant_two hj)
    omega
  have hm := card_le_card (q.mark_terminal_base J)

  obtain ⟨N⟩ := b.has_batch
  have card : (N.claimants.card:ℝ) ≤ ((q.isolates J).card:ℝ) := by exact_mod_cast N.claim_count
  have first := P.cycle_net A G N hx hq hs hsat
  unfold spare at first
  push_cast at first
  rcases dense_cycle_choice hk hp ht hm ne dense with small|large
  · have second := N.all_ticket_rates hx hq
    unfold spare at second
    push_cast at second
    linarith only [first,second,N.dense_tickets hx hq,fee_special hk hp ht hm,small,card]
  have sub : q.isolates J ⊆ q.terminals J := filter_subset _ _
  have other := card_le_card (sdiff_subset_sdiff (q.mark_terminal_base J)
    (show q.isolates J ⊆ q.isolates J from Subset.rfl))
  rw [card_sdiff_of_subset sub] at other
  have not_marked := card_le_card (sdiff_subset_sdiff sub
    (show q.marked J ⊆ q.marked J from Subset.rfl))
  rw [card_sdiff_of_subset (q.mark_terminal_base J)] at not_marked
  have a : (((q.marked J \ q.isolates J).card):ℝ) + (q.isolates J).card ≤
      (q.terminals J).card := by
    exact_mod_cast (show (q.marked J \ q.isolates J).card + (q.isolates J).card ≤
      (q.terminals J).card by omega)
  have i : ((q.isolates J).card:ℝ) ≤ ((q.isolates J ∩ q.marked J).card:ℝ) +
      (((q.terminals J).card-(q.marked J).card:ℕ):ℝ) := by
    have := card_sdiff_add_card_inter (q.isolates J) (q.marked J)
    exact_mod_cast (show (q.isolates J).card ≤ (q.isolates J ∩ q.marked J).card +
      ((q.terminals J).card-(q.marked J).card) by omega)

  have limit := N.all_marked_rates hx hq
  unfold spare at limit
  push_cast at limit
  linarith only [first,limit,large,a,i,card]

theorem cycle_independent (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (hp : 2 ≤ (q.isolates J).card)
    (ne : (q.terminals J).card ≠ (q.isolates J).card + 2) :
    P.localGap A G J + 0.0003*(q.cycles J:ℝ) ≤
      0.05325*((q.lowCuts J).card:ℝ) +
      0.9485*((q.heavyClasses (B.heavy J) J).card:ℝ) := by
  rcases le_or_gt ((q.marked J).card + 2) (q.terminals J).card with sparse|dense
  · have ha : (0:ℝ) ≤ (q.spare (B.heavy J) J:ℝ) :=
      by exact_mod_cast q.spare_nn hj.1 (B.basis _ (mem_filter.mp hj.1).1) (q.relevant_two hj)
    linarith only [P.cycle_sparse A G hx hq hs hsat hj sparse,ha,
      Nat.cast_nonneg (α:=ℝ) (q.isolates J).card]
  exact (P.cycle_dense A G hx hq hs hsat hj hp ne (by omega)).trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.cycle_independent
