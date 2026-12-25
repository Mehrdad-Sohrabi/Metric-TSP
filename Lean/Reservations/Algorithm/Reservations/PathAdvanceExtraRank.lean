import Reservations.PathAdvanceEndUnmarked

/-!
# A direct-rank rebate for counted isolates

Use the empty star forest. The usual two-exit calculation keeps the
exact number of unabsorbed isolates. If an isolate is unmarked, even
a connected upper layer has at least one uncounted isolate.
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
open Paths.Direct

theorem Orientation.extra_layer (o : q.Orientation H J)
    (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (some : (q.isolates J \ q.marked J).Nonempty) (w : ℝ) :
    1.212*count (q.marked J) (q.height J) w ≤ 0.832*rank H (o.edges w) +
      (second:ℝ)*rank H (o.edges w) +
      (1.212*(q.spare H J:ℝ) + 0.438*((q.heavyClasses H J).card:ℝ)) +
      (-0.774)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  have ne : (J \ q.uncounted J w).Nonempty := by
    obtain ⟨i,hi⟩ := hj.2.1
    exact ⟨i,mem_sdiff.mpr ⟨(mem_inter.mp hi).1,q.ordinary_out J w (mem_inter.mp hi).2⟩⟩
  let G := q.indexed (H ∪ o.edges w)
  have sub : q.indexed H ≤ G := q.indexed_mono subset_union_left
  have A := o.retained hh hj.1 w
  have B := o.retained_simple hh w
  have hc := (mem_filter.mp hj.1).2.core_biconnected
  have hU := q.uncounted_sub J w
  have hr := clusters_card_le sub J
  rw [q.component_count hj.1 hh] at hr
  have one := component_limit_base hc ne hU A B
  have miss : (q.countedIsolates J w).card < (q.isolates J).card := by
    obtain ⟨W,hw⟩ := some
    apply card_lt_card
    refine ⟨inter_subset_left,fun h => ?_⟩
    exact (mem_sdiff.mp hw).2 (mem_filter.mp (mem_inter.mp (h (mem_sdiff.mp hw).1)).2).1
  have lower : 2*((q.countedIsolates J w).card:ℤ) + 2*(q.heavyClasses H J).card -
      (q.uncountedHeavy J w).card ≤ 2*o.rB w := by
    rw [rB,componentRank,q.component_count hj.1 hh]
    have total := q.uncounted_total hj.1 hh w
    by_cases hu : 2 ≤ (q.uncounted J w).card
    · have h₂ := two_exits hc A hU hu
      have h₁ := card_le_card (unabsorbed_subset (J:=J) (U:=q.uncounted J w) sub)
      have split := q.split_isolates hj.1 hh w
      have h₃ := selected_card hU B
      dsimp only [G] at *
      omega
    omega
  have nn : 0 ≤ (o.rB w:ℝ) := by
    have non : 0 ≤ o.rB w := by
      rw [rB,componentRank,q.component_count hj.1 hh]
      dsimp only [G] at hr
      omega
    exact_mod_cast non
  have iso : count (q.isolates J ∩ q.marked J) (q.height J) w =
      ((q.countedIsolates J w).card:ℝ) := by
    have eq : ((q.isolates J ∩ q.marked J).filter fun W => w ≤ q.height J W) =
        q.countedIsolates J w := by
      ext W
      simp only [mem_filter,mem_inter,countedIsolates,counted,and_assoc]
    rw [Paths.Graphic.count,eq]
  have bound := (Int.cast_le (R:=ℝ)).mpr lower
  rw [o.rB_eq hj.1 hh w,iso,q.counted_total hj.1 hh w]
  push_cast at bound ⊢
  linarith only [bound,Nat.cast_nonneg (α:=ℝ) (q.uncountedHeavy J w).card,
    mul_le_mul_of_nonneg_right turnMark_limits.2.2.2.2 nn]

theorem extra_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    (some : (q.isolates J \ q.marked J).Nonempty) :
    1.212*q.endHeight J + 1.986*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) ≤
      (∑ e ∈ T \ H, q.cap e) + q.directBudget J +
      0.354*(q.spare H J:ℝ) + 0.128*((q.heavyClasses H J).card:ℝ) := by
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  have hi := ht.direct_ends (α:=0.832) (β:=(second:ℝ)) (k:=1.212) (C:=(Paths.Price.cap:ℝ))
    (ω:= -0.774) (d:=fun _ => 0)
    (fee:=1.212*(q.spare H J:ℝ) + 0.438*((q.heavyClasses H J).card:ℝ))
    (empty_setting hh) o.price (q.marked J) (q.height J)
    (q.isolates J ∩ q.marked J) (q.height J)
    (show 0 ≤ (Column.ell:ℝ) by norm_num [Column.ell])
    (fun i _ => q.height_range hx hq hj.1 i) (fun i _ => q.height_range hx hq hj.1 i)
    (fun e _ => q.height_range hx hq hj.1 (o.fromMark e))
    beta_nn (fun e _ => q.cap_nn hx e) (fun e he => o.bonus_nn hx hq hj.1 he)
    (fun _ h => (notMem_empty _ h).elim) (fun _ h => (notMem_empty _ h).elim)
    (fun e he => o.paid hx hq hj.1 he) (fun w _ _ => by
      rw [union_empty]
      exact o.extra_layer hj hh some w)
  rw [sum_empty,add_zero,← sum_inter_add_sum_sdiff (q.marked J) (q.isolates J),inter_comm] at hi
  have a : 0 ≤ (q.spare H J:ℝ) := by exact_mod_cast q.spare_nn hj.1 hh (q.relevant_two hj)
  have cost := mul_le_mul_of_nonneg_right (show (Column.ell:ℝ) ≤ 0.292 by norm_num [Column.ell])
    (show 0 ≤ 1.212*(q.spare H J:ℝ) + 0.438*((q.heavyClasses H J).card:ℝ) by positivity)
  unfold endHeight
  linarith only [cost,hi,o.total hx hq hj.1,a,Nat.cast_nonneg (α:=ℝ) (q.heavyClasses H J).card]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.extra_integral
