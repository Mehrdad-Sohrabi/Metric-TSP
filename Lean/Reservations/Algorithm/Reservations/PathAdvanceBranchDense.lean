import Reservations.PathAdvanceBranchSparse

/-!
# The last one or two marked levels

With at most one unmarked terminal, the marked-isolate margin in
the height already pays all but at most one ordinary attachment.
The six-terminal exception leaves room for only one claimant by the
two-owner parity theorem. The unused allowance absorbs its .085 fee.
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

theorem dense_ticket_fee {t m p k : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) (ht : p+2*k ≤ t)
    (hm : m ≤ t) (ne : t ≠ p+2) (dense : t ≤ m+1) :
    (Column.ell:ℝ)*jointFee t m p k + 0.205*((t-m:ℕ):ℝ) ≤
      0.742*((t:ℝ)-p-2*k) + 0.368*((k:ℝ)-1) +
      (if p=2 ∧ k=2 ∧ t=6 ∧ m=t then 0.085 else 0) := by
  have cost := fee_special hk hp ht hm
  let fee := if p=2 ∧ k=2 ∧ t=6 ∧ m=t then 85 else 0
  have special : specialFee t m p + 205*(t-m) ≤
      377*(t-p-2*k) + 217*(k-1) + fee := by
    unfold fee specialFee
    split_ifs <;> omega
  have lim : (specialFee t m p:ℝ) + 205*((t-m:ℕ):ℝ) ≤
      377*((t-p-2*k:ℕ):ℝ) + 217*((k-1:ℕ):ℝ) + (fee:ℝ) := by exact_mod_cast special
  rw [Nat.cast_sub hm,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub hk] at lim
  rw [Nat.cast_sub hm]
  unfold fee at lim
  split_ifs at lim ⊢ <;> push_cast at lim <;> linarith only [cost,lim]

namespace BranchBatch
variable {B : q.BlockTrees} (N : q.BranchBatch (B.heavy J) T J)

theorem dense_tickets (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ N.owners, N.tickets U) + q.allMarks J ≤
      B.completionCap J + q.directBudget J +
        (Column.ell:ℝ)*jointFee (q.terminals J).card (q.marked J).card
          (q.isolates J).card (q.heavyClasses (B.heavy J) J).card +
        0.205*((((q.terminals J).card-(q.marked J).card):ℕ):ℝ) := by
  have hj := N.path.rel
  choose p hp top using fun W => exists_max_image (J ∩ q.ordinary)
    (fun U => q.bond q.F U W) hj.2.1
  have basis := N.path.base
  have ticket := N.ticket_pool hx p top
  rw [← sum_inter_add_sum_sdiff (q.isolates J) (q.marked J)] at ticket
  obtain ⟨o⟩ := q.orientation (B.heavy J) hx hq hj.1
  have paid := o.integrated hx hq hj.1 (B.best J (mem_filter.mp hj.1).1)
    (empty_setting basis) (fun _ => 0)
    (fun _ h => (notMem_empty _ h).elim) (fun _ h => (notMem_empty _ h).elim)
    (jointFee (q.terminals J).card (q.marked J).card (q.isolates J).card
      (q.heavyClasses (B.heavy J) J).card) (fun w _ _ => by
        rw [union_empty]
        exact o.joint_layer_price hj basis w)
  rw [sum_empty,add_zero] at paid
  have off : (∑ W ∈ q.isolates J \ q.marked J, leafTicket (q.bond q.F (p W) W)) ≤
      0.205*((((q.terminals J).card-(q.marked J).card):ℕ):ℝ) := by
    have card := card_le_card (sdiff_subset_sdiff
      (show q.isolates J ⊆ q.terminals J from filter_subset _ _)
      (show q.marked J ⊆ q.marked J from Subset.rfl))
    rw [card_sdiff_of_subset (q.mark_terminal_base J)] at card
    refine (sum_le_sum (g:=fun _ => (0.205:ℝ)) fun _ _ => min_le_left _ _).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card) (by norm_num)
  unfold BlockTrees.completionCap
  linarith only [ticket,paid,off,height_tickets hx hq hj p hp]

theorem special_claims (hp : (q.isolates J).card = 2)
    (hk : (q.heavyClasses (B.heavy J) J).card = 2) (ht : (q.terminals J).card = 6)
    (hm : (q.marked J).card = (q.terminals J).card) :
    N.claimants.card ≤ 1 := by
  have hall : q.terminals J ⊆ q.marked J :=
    (eq_of_subset_of_card_le (q.mark_terminal_base J) hm.ge).ge
  have ha : q.spare (B.heavy J) J = 0 := by unfold spare; omega
  rw [card_le_one]
  intro U hu V hv
  by_contra ne
  obtain ⟨_,e,he,ok⟩ := mem_filter.mp hu
  obtain ⟨_,f,hf,ok'⟩ := mem_filter.mp hv
  have a := N.assigned he
  have b := N.assigned hf
  obtain ⟨X,hX,hXa⟩ := a.chord ok
  obtain ⟨Y,hY,hYa⟩ := b.chord ok'
  have hxy : X ≠ Y := fun h => disjoint_left.mp (q.pendantSet_disjoint ne) hX (h ▸ hY)
  exact q.two_owners N.path.rel.1 hall ha hp hk (q.pendantSet_sub hX) (q.pendantSet_sub hY)
    hxy (mem_inter.mp a.owner).1 (mem_inter.mp a.owner).2 (q.neighbors_mem hXa).2
    (mem_inter.mp b.owner).1 (mem_inter.mp b.owner).2 (q.neighbors_mem hYa).2 ne

end BranchBatch

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def clusterFee (_ : PriceRun S B) (J : Finset (Piece n)) : ℝ :=
  if (q.isolates J).card = 2 ∧ (q.heavyClasses (B.heavy J) J).card = 2 ∧
     (q.terminals J).card = 6 ∧ (q.marked J).card = (q.terminals J).card then 0.085 else 0

theorem cycle_ticket_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (hp : 2 ≤ (q.isolates J).card)
    (ne : (q.terminals J).card ≠ (q.isolates J).card + 2) :
    P.localGap A G J ≤
      0.053*((q.isolates J).card:ℝ) + 0.418*(q.cycles J:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  rcases le_or_gt ((q.marked J).card + 2) (q.terminals J).card with sparse|dense
  · have a : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
      by exact_mod_cast q.spare_nn hj.1 b.base (q.relevant_two hj)
    have k : (1:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by exact_mod_cast hk
    linarith only [P.sparse_marks_limit A G hx hq hs hsat hj sparse,a,k]
  have fee := dense_ticket_fee hk hp (by
    have := q.classes_bound hj.1 b.base (q.relevant_two hj)
    omega) (card_le_card (q.mark_terminal_base J)) ne (by omega)
  obtain ⟨N⟩ := b.has_batch
  have card : (N.claimants.card:ℝ) ≤ ((q.isolates J).card:ℝ) := by exact_mod_cast N.claim_count
  have saved : 0.213*(N.claimants.card:ℝ) + P.clusterFee J ≤
      0.213*((q.isolates J).card:ℝ) := by
    unfold clusterFee
    split
    next exc =>
      have one : (N.claimants.card:ℝ) ≤ 1 := by
        exact_mod_cast N.special_claims exc.1 exc.2.1 exc.2.2.1 exc.2.2.2
      rw [exc.1,Nat.cast_ofNat]
      linarith only [one]
    linarith only [card]
  have first := P.branch_net A G N hx hq hs hsat
  have second := N.ticket_rates hx hq
  unfold spare at first second
  push_cast at first second
  unfold clusterFee at saved
  linarith only [first,second,N.dense_tickets hx hq,fee,saved,
    mul_nonneg qe_nonneg (q.hard_nn hx J),q.bridgeCreditAt_nn hx hj.1,
    mul_nonneg tariff_values.2.1 (N.free_nn hx)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.cycle_ticket_limit
