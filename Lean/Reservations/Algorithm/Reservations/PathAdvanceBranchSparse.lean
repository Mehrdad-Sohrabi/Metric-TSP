import Reservations.PathAdvanceBranchStars
import Reservations.PathAdvanceBranchNet

/-!
# Eliminating dependence on the mark count when two terminals are unmarked

A single star forest with .205 per leaf fits the fixed margin in the
direct price. Only the uncontracted rank is needed in this case.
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

theorem leafTicket_mono : Monotone leafTicket :=
  fun _ _ h => min_le_min le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))

theorem height_tickets (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (p : Piece n → Piece n) (hp : ∀ W, p W ∈ J ∩ q.ordinary) :
    q.allMarks J + (∑ W ∈ q.isolates J ∩ q.marked J, leafTicket (q.bond q.F (p W) W)) ≤
      1.25*(∑ W ∈ q.marked J, q.height J W) := by
  rw [inter_comm,← filter_mem_eq_inter,sum_filter,allMarks,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun W hw => ?_
  rw [height,markValue,ite_eq_left hw,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  have hz := (q.mark_delta hx hq hj.1 hw).le
  refine add_le_add le_rfl ?_
  by_cases hi : W ∈ q.isolates J
  · rw [ite_eq_left hi,ite_eq_left (show q.active J ∧ q.isolate J W from
      ⟨hj.2.1,(mem_filter.mp hi).2⟩)]
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
      (marked_ordinary_bond hx hq hj.1 hw hi (hp W)) (by norm_num : (0:ℝ) ≤ 0.75)).trans ?_)
    exact mul_le_mul_of_nonneg_right turnMark_limits.2.2.1 hz
  rw [ite_eq_right hi]
  split
  · exact mul_nonneg (by linarith only [turnMark_limits.2.2.1]) hz
  exact le_rfl

namespace BranchBatch
variable {B : q.BlockTrees} (N : q.BranchBatch (B.heavy J) T J)

theorem ticket_pool (hx : x ∈ subtourLP n) (p : Piece n → Piece n)
    (top : ∀ W, ∀ U ∈ J ∩ q.ordinary, q.bond q.F U W ≤ q.bond q.F (p W) W) :
    (∑ U ∈ N.owners, N.tickets U) ≤ ∑ W ∈ q.isolates J, leafTicket (q.bond q.F (p W) W) := by
    let I := N.owners.biUnion (q.pendantSet (B.heavy J) T J)
    have hi : I ⊆ q.isolates J := by
      intro W hw
      obtain ⟨U,_,h⟩ := mem_biUnion.mp hw
      exact q.pendantSet_sub h
    have hd : (N.owners : Set (Piece n)).PairwiseDisjoint (q.pendantSet (B.heavy J) T J) :=
      fun _ _ _ _ ne => q.pendantSet_disjoint ne
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => leafTicket_nn (q.bond_nn hx ..)))
    unfold I
    rw [sum_biUnion hd]
    exact sum_le_sum fun U hu => sum_le_sum fun W _ => leafTicket_mono (top W U (N.sub hu))

theorem ticket_forest (hx : x ∈ subtourLP n) (hq : q.Full)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card) :
    (∑ U ∈ N.owners, N.tickets U) + q.allMarks J ≤
      B.completionCap J + q.directBudget J +
        0.365*((q.spare (B.heavy J) J:ℝ)+(q.heavyClasses (B.heavy J) J).card - 1) := by
  have hj := N.path.rel
  choose p hp top using fun W => exists_max_image (J ∩ q.ordinary)
    (fun U => q.bond q.F U W) hj.2.1
  have basis := N.path.base
  have ticket := N.ticket_pool hx p top
  rw [← sum_inter_add_sum_sdiff (q.isolates J) (q.marked J)] at ticket
  have paid := ticket_stars hx hq hj basis (B.best _ (mem_filter.mp hj.1).1) hm p hp
    (show q.isolates J \ q.marked J ⊆ q.isolates J from sdiff_subset)
    (empty_setting basis) (fun _ h _ => by
      rw [union_empty]
      exact q.isolate_no_heavy hj.1 basis (mem_sdiff.mp h).1)
  rw [sum_empty,add_zero] at paid
  unfold BlockTrees.completionCap
  linarith only [ticket,paid,height_tickets hx hq hj p hp]

theorem ticket_rates (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ N.owners, N.rate U) ≤ (∑ U ∈ N.owners, N.tickets U) +
      0.213*(N.claimants.card:ℝ) +
      0.418*(q.spare (B.heavy J) J:ℝ) +
      0.836*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) + 0.418*(q.cycles J:ℝ) := by
  have lim := sum_le_sum (s:=N.owners) fun U hu => N.owner_ticket hx hq hu
  have hs : N.claimants ⊆ N.owners := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs,sum_const,nsmul_eq_mul] at lim
  have ht := q.classes_bound N.path.rel.1 N.path.base (q.relevant_two N.path.rel)
  have hk := q.classes_positive N.path.rel.2.1 (B.heavy J)
  have count := (Nat.cast_le (α:=ℝ)).mpr N.exception_count
  rw [Nat.cast_sum,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_sub hk] at count
  push_cast at count
  unfold spare
  push_cast
  linarith only [lim,count]


end BranchBatch

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)


theorem sparse_marks_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card) :
    P.localGap A G J + 0.377*(q.spare (B.heavy J) J:ℝ) +
      0.003*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) ≤
      0.053*((q.isolates J).card:ℝ) + 0.418*(q.cycles J:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  have card : (N.claimants.card:ℝ) ≤ ((q.isolates J).card:ℝ) := by exact_mod_cast N.claim_count
  linarith only [P.branch_net A G N hx hq hs hsat,N.ticket_rates hx hq,N.ticket_forest hx hq hm,card,
    mul_nonneg qe_nonneg (q.hard_nn hx J),q.bridgeCreditAt_nn hx hj.1,
    mul_nonneg tariff_values.2.1 (N.free_nn hx)]


end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.sparse_marks_limit
