import Reservations.PathAdvanceBranchDense
import Reservations.PathAdvanceBranchMarked

/-!
# Settling all but extra components and cycles in the densely marked case

For at most one unmarked terminal, the surplus on individual marked
isolates pays for large isolate counts. For small counts use the
contracted direct rank and the parity of the terminal incidence sum.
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

theorem dense_cut_choice {p k t m : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) (ht : p+2*k ≤ t)
    (hm : m ≤ t) (ne : t ≠ p+2) (dense : t ≤ m+1) (odd : t % 2 = 1 → m < t) :
    106*(p:ℝ) + 2*(specialFee t m p:ℝ) + 410*((t-m:ℕ):ℝ) ≤
      754*((t:ℝ)-p-2*k) + 1067*((k:ℝ)-1) ∨
    1460 + 400*((t-m:ℕ):ℝ) + 91*((k:ℝ)-1) ≤
      302*(p:ℝ) + 754*((t:ℝ)-p-2*k) := by
  have a : 106*p + 2*specialFee t m p + 410*(t-m) ≤ 754*(t-p-2*k) + 1067*(k-1) ∨
      1460 + 400*(t-m) + 91*(k-1) ≤ 302*p + 754*(t-p-2*k) := by
    have h : t = 5 → m < t := fun eq => odd (by rw [eq])
    clear odd
    unfold specialFee
    split
    · by_cases p2 : p = 2 <;> by_cases k1 : k = 1 <;> omega
    by_cases k1 : k = 1 <;> omega
  have lim : 106*(p:ℝ) + 2*(specialFee t m p:ℝ) + 410*((t-m:ℕ):ℝ) ≤
      754*((t-p-2*k:ℕ):ℝ) + 1067*((k-1:ℕ):ℝ) ∨
      1460 + 400*((t-m:ℕ):ℝ) + 91*((k-1:ℕ):ℝ) ≤
      302*(p:ℝ) + 754*((t-p-2*k:ℕ):ℝ) := by exact_mod_cast a
  rw [Nat.cast_sub (by omega : 2*k ≤ t-p),Nat.cast_sub (by omega : p ≤ t),Nat.cast_sub hk] at lim
  push_cast at lim
  exact lim

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)


theorem dense_cut_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (hp : 2 ≤ (q.isolates J).card)
    (ne : (q.terminals J).card ≠ (q.isolates J).card + 2)
    (dense : (q.terminals J).card ≤ (q.marked J).card + 1) :
    P.localGap A G J ≤ 0.3165*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.418*(q.cycles J:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  have hk := q.classes_positive hj.2.1 (B.heavy J)

  have ht : (q.isolates J).card + 2*(q.heavyClasses (B.heavy J) J).card ≤
      (q.terminals J).card := by
    have := q.classes_bound hj.1 b.base (q.relevant_two hj)
    omega
  have hm := card_le_card (q.mark_terminal_base J)
  rcases dense_cut_choice hk hp ht hm ne dense (q.odd_mark_bound hb) with small|large
  · obtain ⟨N⟩ := b.has_batch
    have card : (N.claimants.card:ℝ) ≤ ((q.isolates J).card:ℝ) := by exact_mod_cast N.claim_count
    have first := P.branch_net A G N hx hq hs hsat
    have second := N.ticket_rates hx hq
    unfold spare at first second
    push_cast at first second
    linarith only [first,second,N.dense_tickets hx hq,fee_special hk hp ht hm,small,card,
      mul_nonneg qe_nonneg (q.hard_nn hx J),q.bridgeCreditAt_nn hx hj.1,
      mul_nonneg tariff_values.2.1 (N.free_nn hx)]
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
  have limit := P.marked_cycle_limit A G hx hq hs hsat hj
  unfold spare at limit
  push_cast at limit
  linarith only [limit,large,a,i]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.dense_cut_limit
