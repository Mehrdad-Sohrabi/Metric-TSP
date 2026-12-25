import Reservations.SoftNextDimensions

/-!
# §6.7. Reserving part of the direct-edge completion on a single path

At a disconnected height every counted mark raises the rank. At a
connected height the rank is the number of isolates. This proves a
scaled version of the direct comparison in which a fraction of the
completion is kept to pay failed tests.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure Paths.Direct
set_option maxHeartbeats 4800000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {B : q.BlockTrees} {S : q.PriceSeed}

theorem Orientation.pole_layer (o : q.Orientation H J)
    (g : q.TwoPoles J) (hh : Forest H (q.heavyPool J)) {rate : ℝ}
    (hr : 0 ≤ rate) (hr' : rate ≤ 1.986)
    (full : rate*((q.marked J).card:ℝ) ≤ 1.986*((q.isolates J).card:ℝ)) (w : ℝ) :
    rate*count (q.marked J) (q.height J) w ≤ 0.832*rank H (o.edges w) +
      (second:ℝ)*rank H (o.edges w) := by
  have small := q.counted_sub J w
  have ne : (J \ q.uncounted J w).Nonempty := by
    obtain ⟨i,hi⟩ := g.rel.2.1
    exact ⟨i,mem_sdiff.mpr ⟨(mem_inter.mp hi).1,q.ordinary_out J w (mem_inter.mp hi).2⟩⟩
  have lim := component_limit_base (mem_filter.mp g.rel.1).2.core_biconnected ne
    (q.uncounted_sub _ _) (o.retained hh g.rel.1 w) (o.retained_simple hh w)
  rw [uncounted,card_sdiff_of_subset small,g.size] at lim
  have sub : (q.counted J w).card ≤ (q.marked J).card := card_le_card (filter_subset _ _)
  rw [o.rB_eq g.rel.1 hh,rB,componentRank,q.component_count g.rel.1 hh,g.components hh,
    Nat.cast_add,Nat.cast_one,show (second:ℝ) = 1.15400023 by norm_num [second,Column.xiF]]
  change rate*((q.counted J w).card:ℝ) ≤ _
  push_cast
  by_cases one : (clusters (q.indexed (H ∪ o.edges w)) J).card ≤ 1
  · have h : ((clusters (q.indexed (H ∪ o.edges w)) J).card:ℝ) ≤ 1 := by exact_mod_cast one
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sub) hr,full,h,
      Nat.cast_nonneg (α:=ℝ) (q.isolates J).card]
  have h : ((clusters (q.indexed (H ∪ o.edges w)) J).card:ℝ)+(q.counted J w).card ≤
      (q.isolates J).card+(1:ℝ) := by
    exact_mod_cast (by omega : (clusters (q.indexed (H ∪ o.edges w)) J).card+
      (q.counted J w).card ≤ (q.isolates J).card+1)
  have nn := Nat.cast_nonneg (α:=ℝ) (q.counted J w).card
  linarith only [h,mul_le_mul_of_nonneg_right hr' nn,nn]

theorem pole_integral (hx : x ∈ subtourLP n) (hq : q.Full) (g : q.TwoPoles J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    {rate : ℝ} (hr : 0 ≤ rate) (hr' : rate ≤ 1.986)
    (full : rate*((q.marked J).card:ℝ) ≤ 1.986*((q.isolates J).card:ℝ)) :
    rate*(∑ U ∈ q.marked J, q.height J U) ≤ (∑ e ∈ T \ H, q.cap e) + q.directBudget J := by
  obtain ⟨o⟩ := q.orientation H hx hq g.rel.1
  have paid := ht.direct (empty_setting hh) o.price (q.marked J) (q.height J)
    (show 0 ≤ (Column.ell:ℝ) by norm_num [Column.ell])
    (fun i _ => q.height_range hx hq g.rel.1 i)
    (fun e _ => q.height_range hx hq g.rel.1 (o.fromMark e))
    beta_nn (fun e _ => q.cap_nn hx e) (fun e he => o.bonus_nn hx hq g.rel.1 he)
    (d:=fun _ => 0) (fun _ h => (notMem_empty _ h).elim) (fun _ h => (notMem_empty _ h).elim)
    (fun e he => o.paid hx hq g.rel.1 he)
    (fee:=0) (k:=rate) (fun w _ _ => by
      rw [union_empty,add_zero]
      exact o.pole_layer g hh hr hr' full w)
  rw [sum_empty,add_zero,mul_zero,add_zero] at paid
  exact paid.trans (add_le_add le_rfl (o.total hx hq g.rel.1))

theorem pole_marks (hx : x ∈ subtourLP n) (hq : q.Full) (g : q.TwoPoles J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    {r : ℝ} (hr : 0.63 ≤ r)
    (full : 1.25*((q.marked J).card:ℝ) ≤ r*1.986*((q.isolates J).card:ℝ)) :
    q.allMarks J ≤ r*((∑ e ∈ T \ H, q.cap e) + q.directBudget J) := by
  have pos : 0 < r := by linarith only [hr]
  have rate : 1.25/r ≤ 1.986 := by
    rw [div_le_iff₀ pos]; linarith only [hr]
  have lim : 1.25/r*((q.marked J).card:ℝ) ≤ 1.986*((q.isolates J).card:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith only [full]
  have paid := mul_le_mul_of_nonneg_left
    (pole_integral hx hq g hh ht (div_nonneg (by norm_num) pos.le) rate lim) pos.le
  rw [← mul_assoc,mul_div_cancel₀ _ pos.ne'] at paid
  refine le_trans ?_ paid
  rw [allMarks,mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [markValue,height,ite_eq_left hp,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  refine le_add_of_nonneg_right ?_
  split
  · exact mul_nonneg (by norm_num [Paths.Price.ν,Paths.Price.τ,Paths.Price.bp,Paths.Price.eps,
      Column.f,Column.zeta,Column.mu,Column.rho,Column.v]) (q.mark_delta hx hq g.rel.1 hp).le
  exact le_rfl

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem pole_funding (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (g : q.TwoPoles J)
    (hz : q.cycles J = 0) :
    P.localGap A G J + 0.160*((q.isolates J).card:ℝ) + B.completionCap J +
      q.directBudget J ≤ 0.209*(P.failures J:ℝ) + q.allMarks J := by
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis _ hb
  have few := g.many
  have hi : 3 ≤ (q.terminals J).card := by rw [g.size]; omega
  have h := P.live_funding A G hx hq hs hsat hj hi HeavyDirections.middleRate
    ((show qE ≤ (Paths.Price.w₀:ℝ) by
      norm_num [Paths.Price.w₀,Column.k,Column.f,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
        Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
        Column.theta,Column.R]).trans weight_limits.2.1)
  have hn : 0 ≤ liveCredit B J qE 0.048 := by
    have bound : qE ≤ (Paths.Price.w₀:ℝ) := by
      norm_num [Paths.Price.w₀,Column.k,Column.f,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
        Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
        Column.theta,Column.R]
    have zero : liveCount B J = 0 := (q.circuit J).live_zero hj hh hz
    have hc := (q.circuit J).live_pressure hj (P.order.priority hx hq J hb)
    unfold liveCount at zero
    rw [hz,zero,Nat.cast_zero] at hc
    rw [liveCredit,max_eq_right (sub_nonpos.mpr bound),chargedCount,liveCount,zero,Nat.zero_min,
      Nat.cast_zero]
    linarith only [mul_le_mul_of_nonneg_left (show 0 ≤ (q.circuit J).pressure by
      linarith only [hc]) qe_nonneg]
  have spare_zero : (q.spare (B.heavy J) J:ℝ) = 0 := by
    unfold spare
    rw [g.components hh,g.size]
    push_cast
    ring
  rw [localGap,ite_eq_left hj.2]
  rw [spare_zero,g.components hh,Nat.cast_one] at h
  linarith only [h,hn,P.xp_nn A G hx hq hf hb,q.bridgeCreditAt_nn hx hj.1]

theorem pole_charge (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (g : q.TwoPoles J)
    (hz : q.cycles J = 0) {r : ℝ} (hr : 0.63 ≤ r) (hr' : r ≤ 1)
    (full : 1.25*((q.marked J).card:ℝ) ≤ r*1.986*((q.isolates J).card:ℝ)) :
    P.localGap A G J + 0.160*((q.isolates J).card:ℝ) +
      (1-r)*0.428*min ((q.marked J).card:ℝ) ((q.isolates J).card:ℝ) ≤
      0.209*(P.failures J:ℝ) := by
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis _ hb
  have cap := pole_marks hx hq g hh (B.best J hb) hr full
  have low := captured_direct (B:=B) hx hq hj
  have h := P.pole_funding A G hx hq hs hf hsat g hz
  have spare_zero : (q.spare (B.heavy J) J:ℝ) = 0 := by
    unfold spare
    rw [g.components hh,g.size]
    push_cast
    ring
  have cap' : 0.428*min ((q.marked J).card:ℝ) ((q.isolates J).card:ℝ) ≤
      B.completionCap J + q.directBudget J := by
    refine le_trans (le_trans ?_ low) (le_add_of_nonneg_right (q.direct_nonneg hx hq hj.1))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [directCount,spare_zero,g.components hh,endPenalty,g.size,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat]
    refine le_trans ?_ (le_max_right _ _)
    rcases le_total ((q.marked J).card:ℝ) (q.isolates J).card with m|m
    · rw [min_eq_left m,max_eq_left (by linarith only [m])]
      linarith
    rw [min_eq_right m,max_eq_right (by linarith only [m])]
    linarith
  unfold BlockTrees.completionCap at h cap'
  linarith only [h,cap,mul_le_mul_of_nonneg_left cap' (sub_nonneg.mpr hr')]

theorem pole_limits (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (g : q.TwoPoles J)
    (hz : q.cycles J = 0) (h : 0 < P.localGap A G J) :
    let p := (q.isolates J).card
    let m := (q.marked J).card
    (m ≤ p → 160*p+158*m < 209*P.failures J) ∧
      (p ≤ m → 3*m ≤ 4*p → 228*p < 209*P.failures J) := by
  dsimp only
  have nn := Nat.cast_nonneg (α:=ℝ) (q.isolates J).card
  have nonneg := Nat.cast_nonneg (α:=ℝ) (q.marked J).card
  constructor
  · intro hm
    have low : ((q.marked J).card:ℝ) ≤ (q.isolates J).card := by exact_mod_cast hm
    have charge := P.pole_charge A G hx hq hs hf hsat g hz (r:=0.63) le_rfl (by norm_num)
      (by linarith only [low,nn])
    rw [min_eq_left low] at charge
    have bound : 160*((q.isolates J).card:ℝ)+158*((q.marked J).card:ℝ) <
        209*(P.failures J:ℝ) := by linarith only [charge,h,nonneg]
    exact_mod_cast bound
  intro hm hm'
  have low : ((q.isolates J).card:ℝ) ≤ (q.marked J).card := by exact_mod_cast hm
  have high : 3*((q.marked J).card:ℝ) ≤ 4*((q.isolates J).card:ℝ) := by exact_mod_cast hm'
  have charge := P.pole_charge A G hx hq hs hf hsat g hz (r:=0.84) (by norm_num) (by norm_num)
    (by linarith only [high,nn])
  rw [min_eq_right low] at charge
  have bound : 228*((q.isolates J).card:ℝ) < 209*(P.failures J:ℝ) :=
    by linarith only [charge,h,nn]
  exact_mod_cast bound

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.pole_charge

#print axioms Reservations.Bands.Region.Schedule.PriceRun.pole_limits
