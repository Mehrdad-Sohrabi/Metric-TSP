import Reservations.PathAdvanceCeiling
import Reservations.SoftNextDimensions

/-!
# §6.7. A price bound proportional to the number of isolates

Use the two exit counts simultaneously, before integrating in the
height. The resulting estimate applies to the actual oriented tree
and earlier edges in a marked or unmarked block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure Paths.Direct
set_option maxHeartbeats 5100000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}

theorem Orientation.joint_layer_price (o : q.Orientation H J)
    (hj : q.relevant J) (hh : Forest H (q.heavyPool J)) (w : ℝ) :
    1.25*count (q.marked J) (q.height J) w ≤ 0.832*rank H (o.edges w) +
      (second:ℝ)*rank H (o.edges w) + jointFee (q.terminals J).card (q.marked J).card
        (q.isolates J).card (q.heavyClasses H J).card := by
  have small := q.counted_sub J w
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
  have one := component_limit_base hc ne hU A B
  have limit : (clusters G J).card ≤ 1 ∨
      2*(clusters G J).card ≤ (q.uncounted J w).card + (q.isolates J).card := by
    by_cases hu : 2 ≤ (q.uncounted J w).card
    · right
      have h₂ := two_exits hc A hU hu
      have h₁ := card_le_card (unabsorbed_subset (J:=J) (U:=q.uncounted J w) sub)
      rw [q.unabsorbed_eq hj.1 hh (show q.uncounted J w ⊆ q.terminals J from sdiff_subset)] at h₁
      have h₃ := card_le_card (show q.isolates J ∩ q.uncounted J w ⊆ q.isolates J from
        inter_subset_left)
      rw [selected_card hU B]
      dsimp only [G] at *
      omega
    left
    dsimp only [G] at *
    omega
  have eq : (q.uncounted J w).card = (q.terminals J).card - (q.counted J w).card :=
    card_sdiff_of_subset small
  rw [eq] at one limit
  rw [q.component_count hj.1 hh] at hr
  rw [o.rB_eq hj.1 hh,rB,componentRank,q.component_count hj.1 hh,Nat.cast_add]
  exact joint_layer (by norm_num [second,Column.xiF] : (second:ℝ) = 1.15400023)
    (card_le_card (show q.counted J w ⊆ q.marked J from filter_subset _ _))
    (card_le_card (q.mark_terminal_base J)) one limit hr

theorem joint_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap) :
    q.allMarks J ≤ (∑ e ∈ T \ H, q.cap e) + q.directBudget J +
      (Column.ell:ℝ)*jointFee (q.terminals J).card (q.marked J).card
        (q.isolates J).card (q.heavyClasses H J).card := by
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  have paid := o.integrated hx hq hj.1 ht (empty_setting hh) (fun _ => 0)
    (fun _ h => (notMem_empty _ h).elim) (fun _ h => (notMem_empty _ h).elim)
    (jointFee (q.terminals J).card (q.marked J).card (q.isolates J).card
      (q.heavyClasses H J).card) (fun w _ _ => by
        rw [union_empty]
        exact o.joint_layer_price hj hh w)
  rw [sum_empty,add_zero] at paid
  refine le_trans ?_ paid
  rw [allMarks,mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [markValue,height,ite_eq_left hp,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  refine le_add_of_nonneg_right ?_
  split
  · exact mul_nonneg (by norm_num [Paths.Price.ν,Paths.Price.τ,Paths.Price.bp,Paths.Price.eps,
      Column.f,Column.zeta,Column.mu,Column.rho,Column.v]) (q.mark_delta hx hq hj.1 hp).le
  exact le_rfl

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem both_caps (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (five : 5 ≤ (q.terminals J).card) :
    P.localGap A G J ≤ 0.300*((q.isolates J).card:ℝ) ∧
      P.localGap A G J ≤ 0.086*((↑(J.card - 1:ℕ)):ℝ) ∧
      failureTest (q.terminals J).card (q.marked J).card (q.isolates J).card
        (q.heavyClasses (B.heavy J) J).card (q.cycles J) (P.failures J) := by
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have hd := r.data
  unfold liveData at hd
  have multi := P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h
  have joint := P.direct_joint A hx hq hr (card_pos.mp (by omega))
  have hb := (mem_filter.mp hj).1
  have hn := P.xp_nn A G hx hq hf hb
  have he := q.bridgeCreditAt_nn hx hj
  have marks := joint_integral hx hq hr (B.basis _ hb) (B.best _ hb)
  have ha : (q.spare (B.heavy J) J:ℝ) =
      (q.terminals J).card - ((q.isolates J).card:ℝ)-2*(q.heavyClasses (B.heavy J) J).card := by
    unfold spare
    push_cast
    rfl
  have rates : qE ≤ (Paths.Price.w₀:ℝ) ∧ 0.262 ≤ 2*qE ∧
      qE*(2*(Column.f:ℝ)) ≤ 0.044 := by
    norm_num [Paths.Price.w₀,Column.k,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
      Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
      Column.theta,Column.R,Column.f]
  have hh := P.live_funding A G hx hq hs hsat hr (by omega) HeavyDirections.middleRate
    (rates.1.trans weight_limits.2.1)
  rw [liveCredit,max_eq_right (sub_nonpos.mpr rates.1),zero_mul,sub_zero,ha] at hh
  have ho := P.order.priority hx hq J hb
  have hc := mul_le_mul_of_nonneg_left ((q.circuit J).live_pressure hr ho)
    HeavyDirections.middleRate.weight_nn
  have bound : (q.isolates J).card + P.failures J ≤ J.card-1 := by
    have cover := B.best J hb
    have count := q.completion_count hj (B.basis J hb) cover.toForest cover.keeps
    have size := q.basis_card hb cover.toForest
    have split := card_sdiff_add_card_eq_card cover.keeps
    have sub : P.failures J ≤ (B.heavy J).card := card_le_card sdiff_subset
    have one := hd.hk
    omega
  have mid : P.localGap A G J + 0.160*((q.isolates J).card:ℝ) +
      1.160*(((q.terminals J).card:ℝ) - (q.isolates J).card -
        2*(q.heavyClasses (B.heavy J) J).card) +
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1)+0.218*(q.cycles J:ℝ) ≤
      0.209*(P.failures J:ℝ)+(Column.ell:ℝ)*jointFee (q.terminals J).card (q.marked J).card
        (q.isolates J).card (q.heavyClasses (B.heavy J) J).card+
      0.096*(chargedCount B J:ℝ)+0.044*(liveCount B J:ℝ) := by
    rw [localGap,ite_eq_left hr.2]
    unfold BlockTrees.completionCap at hh
    unfold liveCount at *
    linarith only [hn,he,marks,hh,hc,
      mul_le_mul_of_nonneg_right rates.2.1 (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
      mul_le_mul_of_nonneg_right rates.2.2
        (add_nonneg (Nat.cast_nonneg (α:=ℝ) ((q.circuit J).liveStrings (B.heavy J)).card)
          (Nat.cast_nonneg (α:=ℝ) (q.cycles J)))]
  refine ⟨(joint_bound hd.hk multi hd.ht five hd.marks hd.support hd.charged joint mid).1,
    (joint_rank_bound hd.hk multi hd.ht five hd.marks (q.odd_mark_bound hb)
      hd.support hd.large joint mid).trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast bound) (by norm_num)),
    failure_test hd.hk multi hd.ht hd.marks hd.rank hd.large
      (fun hz => (q.circuit J).live_zero hr (B.basis J hb) hz) h mid⟩

theorem isolate_cap (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (five : 5 ≤ (q.terminals J).card) :
    P.localGap A G J ≤ 0.300*((q.isolates J).card:ℝ) := by
  exact (P.both_caps A G hx hq hs hf hsat hp hj h five).1

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.isolate_cap

#print axioms Reservations.Bands.Region.Schedule.PriceRun.both_caps
