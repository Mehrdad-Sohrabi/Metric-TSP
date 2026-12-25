import Reservations.PathAdvanceCrowded
import Reservations.PathAdvanceHeight
import Reservations.PathAdvanceMarkPrice
import Reservations.PathAdvanceRoot

/-!
# §6.7. A sufficient geometric condition and a finite-size result

Summing the estimate per basis edge over the block forests uses at
most one unit per paid Kruskal edge. The total price can be much less
than the number of such edges times the largest regional price. In
either case the same root allowance applies.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem cyclic_rank_le (q : Schedule R R.children) :
    ∑ J ∈ q.cyclic, (J.card-1) ≤ R.children.card-1 := by
  have sub := card_le_card q.final_sub
  have rate : (∑ J ∈ q.blocks.blocks, (J.card-1)) + q.pieces.card = q.final.card :=
    q.blocks.rank
  have pos : 1 ≤ q.pieces.card := card_pos.mpr (q.final_nonempty.image _)
  exact le_trans (sum_le_sum_of_subset (filter_subset _ _)) (by omega)

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem five_of_positive (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : 5 ≤ (q.terminals J).card := by
  have hb := P.bounded_of_pos A G hx hq hs hf hsat hp hj h
  have hd := hb.1.live.data
  unfold liveData at hd
  have many := hb.1.many
  have terminals := hd.ht
  have classes := hd.hk
  by_contra! small
  exact h.not_ge (P.two_four_paid A G hx hq hs hf hsat hp hj (by omega) (by omega))

def failureSupport (J : Finset (Piece n)) : Prop :=
  failureTest (q.terminals J).card (q.marked J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card (q.cycles J) (P.failures J) ∧
  4 ≤ P.failures J ∧
  (P.failures J ≤ 4 →
    q.Straight (B.heavy J) (q.portion P.tree J) J ∧
      (q.isolates J).card = 3 ∧ (q.marked J).card = 0)

theorem failures_of_positive (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.failureSupport J := by
  have five := P.five_of_positive A G hx hq hs hf hsat hp hj h
  have test := (P.both_caps A G hx hq hs hf hsat hp hj h five).2.2
  have hb := (mem_filter.mp hj).1
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hd := r.data
  unfold liveData at hd
  have multi := P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h
  obtain ⟨many,four,three⟩ := test.small hd.hk multi hd.ht five (q.odd_mark_bound hb)
  by_cases more : 5 ≤ P.failures J
  · exact ⟨test,by omega,fun small => by omega⟩
  obtain ⟨size,lo,hi,_⟩ := four (by omega)
  have g : q.TwoPoles J := ⟨r.prior.shape.support.shape.focused.rel,size,multi⟩
  have b : q.Straight (B.heavy J) (q.portion P.tree J) J :=
    ⟨g,by rw [g.rank,r.prior.shape.poles g],B.basis J hb,
      q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨low,high⟩ := P.pole_limits A G hx hq hs hf hsat g b.zero h
  have plain := (P.bounded_of_pos A G hx hq hs hf hsat hp hj h).1
  have plain' : (q.marked J).card = 0 →
      4 ≤ P.failures J ∧ (q.isolates J).card = 3 := by
    intro hm
    have := (P.short_bound A G hx hq hs hf hsat hp hj h hm (by omega)).1
    exact ⟨(plain.unmarked hm).2.1,by omega⟩
  have odd : (q.isolates J).card = 3 ∨ (q.isolates J).card = 5 →
      (q.marked J).card < (q.terminals J).card := by
    intro small
    exact q.odd_mark_bound hb (by omega)
  have total := hd.marks
  rw [size] at total odd
  obtain ⟨n4,cases⟩ := few_cases lo hi (by omega) (fun hf => (three (by omega)).1)
    total odd plain' low high
  have none : (q.marked J).card = 0 := by
    by_contra! hm
    obtain ⟨one,_⟩ := P.mark_limits A G hx hq hs hf hsat b (card_pos.mp (by omega)) h
    have large : 3 ≤ (q.marked J).card := by omega
    have lim : P.failures J ≤ 2 := b.crowded_failures (by omega) (by omega)
    omega
  exact ⟨test,n4,fun _ => ⟨b,by omega,none⟩⟩

theorem few_marked_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hm : (q.marked J).Nonempty) (few : P.failures J ≤ 4) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  have zero := ((P.failures_of_positive A G hx hq hs hf hsat hp hj h).2.2 few).2.2
  exact (card_pos.mpr hm).ne' zero

theorem few_failures_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (few : P.failures J ≤ 3) : P.localGap A G J ≤ 0 := by
  by_contra! h
  have := (P.failures_of_positive A G hx hq hs hf hsat hp hj h).2.1
  omega

theorem local_rank_cap (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) :
    P.localGap A G J ≤ 0.086*(↑(J.card-1:ℕ):ℝ) := by
  rcases le_or_gt (P.localGap A G J) 0 with h|h
  · exact h.trans (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  exact (P.both_caps A G hx hq hs hf hsat hp hj h
    (P.five_of_positive A G hx hq hs hf hsat hp hj h)).2.1

theorem regional_rank_cap (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel) :
    ∑ J ∈ q.cyclic, P.localGap A G J ≤ 0.086*(↑(R.children.card-1:ℕ):ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr q.cyclic_rank_le) (by norm_num))
  rw [Nat.cast_sum,mul_sum]
  exact sum_le_sum fun J hj => P.local_rank_cap A G hx hq hs hf hsat hp hj

end PriceRun
end Bands.Region.Schedule

namespace Grid.PriceFamily.Played.Tracking
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} {a : Played P W} (t : a.Tracking)

theorem price_mass_le (hc : IsMetric c) (r : Fin n) (ht : IsKruskal (-c) K) (d : Bands c x) :
    (∑ e ∈ K, Grid.basePrice d.u (c e)) ≤ (↑(n-1:ℕ):ℝ)*Schedules.priceCeiling hc d r := by
  have count : (∑ R : d.Region, (R.children.card-1)) ≤ n-1 := by
    rw [Grid.children_total ht]
    have size := ht.1.2.1
    have sub := card_le_card (filter_subset (fun e => 0 < c e) K)
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count)
    (Schedules.ceiling_nonneg hc d r))
  rw [← Bands.merger_total d ht hc,Nat.cast_sum,sum_mul]
  exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
    (Schedules.region_le_ceiling hc r R) (Nat.cast_nonneg _)

theorem bridges_mass (hc : IsMetric c) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy) :
    a.afterBridges ≤ 0.086 * ∑ e ∈ K, Grid.basePrice d.u (c e) := by
  rw [afterBridges,← Bands.merger_total d ht hc,mul_sum]
  refine sum_le_sum fun R _ => ?_
  rw [← mul_assoc (0.086:ℝ), mul_comm (_ * _) R.price]
  exact mul_le_mul_of_nonneg_left
    ((P.search R).regional_rank_cap (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R)) (d.positive R.level).le

theorem priced_of_mass (hc : IsMetric c) (r : Fin n) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy)
    (small : 0.086 * (∑ e ∈ K, Grid.basePrice d.u (c e)) ≤ L.rootReserve hc r) :
    t.priced hc r :=
  t.priced_of_reserve hc r full h ((t.bridges_mass hc ht full h).trans small)

theorem mass_of_small (hc : IsMetric c) (r : Fin n) (ht : IsKruskal (-c) K)
    (L : d.Schedules hx) (small : n ≤ 88) :
    0.086 * (∑ e ∈ K, Grid.basePrice d.u (c e)) ≤ L.rootReserve hc r := by
  refine le_trans (mul_le_mul_of_nonneg_left (price_mass_le hc r ht d) (by norm_num)) ?_
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Schedules.ceiling_nonneg hc d r))
    (L.reserve_amount hc r)
  have count : (↑(n-1:ℕ):ℝ) ≤ 87 := by exact_mod_cast (by omega : n-1 ≤ 87)
  linarith only [count]

end Grid.PriceFamily.Played.Tracking
namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

/-- All conclusions of `PathEstimates` in the range up to 88 cities.
No further local or aggregate price hypothesis is used. -/
theorem pathEstimates_small {n : ℕ} {c x : Vec (n+1)} {D : Bands c x}
    {hx : x ∈ subtourLP (n+1)} (L : D.Schedules hx) (hn : 3 ≤ n+1) (small : n+1 ≤ 88)
    (hc : IsMetric c) (unit : lpCost c x = 1) (K : Finset (Label (n+1))) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) {T : Labels (n+1)} (W : Schedules.Realized L T) :
    ∃ F : Grid.Blocks L, ∀ (C : ChildTrees D) (sub : ∀ R, (F.optimized R).lift ⊆ C.tree R),
      ∃ g u, PaperComparisons hc (((C.fullPrescription K).withMid (F.middleSet K sub)).links L hc ht)
        W (Fin.last n) g u := by
  obtain ⟨P,_,a,t,h⟩ := softStrategy L hn hc full W
  exact ⟨P.bases,t.priced_payment hc (Fin.last n) hn unit ht full h.toPrepared
    (t.priced_of_mass hc (Fin.last n) ht full h (mass_of_small hc (Fin.last n) ht L small))⟩

end Manuscript
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.local_rank_cap
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.bridges_mass
#print axioms Reservations.Manuscript.pathEstimates_small

#print axioms Reservations.Bands.Region.Schedule.PriceRun.few_failures_paid

#print axioms Reservations.Bands.Region.Schedule.PriceRun.few_marked_paid
