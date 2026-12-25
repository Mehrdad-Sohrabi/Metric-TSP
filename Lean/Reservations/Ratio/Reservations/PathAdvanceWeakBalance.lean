import Reservations.PathAdvanceWeakLoading
import Reservations.PathAdvanceCycleBalance

/-!
# Further restriction to weak cuts with a large neighborhood or bond

For the extra restriction only, debit all the quiet weak isolates
to the block cut deficiency. Keep the earlier signed and circuit
estimates as independent alternatives.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Global Exposure
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def busyCeiling (_ : PriceRun S B) (J : Finset (Piece n)) : ℝ :=
  0.049*((q.busySplits J).card:ℝ) + 0.365*(((q.marked J \ q.isolates J).card):ℝ) +
    0.418*(q.cycles J:ℝ) - 0.742*(q.spare (B.heavy J) J:ℝ) -
    0.368*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) -
    0.200*(((q.isolates J ∩ q.marked J).card):ℝ)

def busyTest (J : Finset (Piece n)) : Prop :=
  0 < P.busyCeiling J ∧
    (q.cycles J = 0 → (q.marked J \ q.isolates J).card = 0 →
      8 ≤ (q.busySplits J).card ∧
        ((q.heavyClasses (B.heavy J) J).card = 1 → 16 ≤ (q.busySplits J).card))

theorem busy_positive (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) :
    P.localGap A G J ≤ P.busyCeiling J + q.cutDeficit J ∧ P.busyTest J := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have non := q.cutDeficit_nn (mem_filter.mp hj).1
  have h : 0 < P.localGap A G J := non.trans_lt price
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have lim : P.localGap A G J ≤ P.busyCeiling J + q.cutDeficit J := by
    unfold busyCeiling
    linarith only [P.weak_cycle_limit A G hx hq hs hsat hr,quiet_debit hx hr]
  have h₀ : 0 < P.busyCeiling J := by linarith only [price,lim]
  refine ⟨lim,h₀,?_⟩
  intro noCycle noMarks
  have act : 0 < P.offPathUnits A G J := by
    by_contra! zero
    have old := P.offPath_limit A G hx hq hs hf hsat hp J
    rw [Nat.eq_zero_of_le_zero zero,Nat.cast_zero,mul_zero,mul_zero] at old
    exact pos.not_ge old
  have ne := (P.offPath_support A G act).2.1
  have classes := q.classes_positive hr.2.1 (B.heavy J)
  have room := q.classes_bound hr.1 (B.basis J (mem_filter.mp hj).1) (q.relevant_two hr)
  rw [busyCeiling,noCycle,noMarks,Nat.cast_zero] at h₀
  have hm := Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card
  have u : (1:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by exact_mod_cast classes
  have ha : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj (B.basis J (mem_filter.mp hj).1) (q.relevant_two hr))
  have one (eq : (q.heavyClasses (B.heavy J) J).card = 1) : 16 ≤ (q.busySplits J).card := by
    have ha' : (1:ℝ) ≤ (q.spare (B.heavy J) J:ℝ) := by
      exact_mod_cast (show 1 ≤ q.spare (B.heavy J) J by unfold spare; omega)
    by_contra! hsmall
    have small : ((q.busySplits J).card:ℝ) ≤ 15 := by
      exact_mod_cast (show (q.busySplits J).card ≤ 15 by omega)
    linarith only [small,ha',u,h₀,hm]
  refine ⟨?_,one⟩
  by_cases eq : (q.heavyClasses (B.heavy J) J).card = 1
  · exact le_trans (by decide : 8 ≤ 16) (one eq)
  have u' : (2:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by
    exact_mod_cast (show 2 ≤ (q.heavyClasses (B.heavy J) J).card by omega)
  by_contra! hsmall
  have small : ((q.busySplits J).card:ℝ) ≤ 7 := by
    exact_mod_cast (show (q.busySplits J).card ≤ 7 by omega)
  linarith only [small,ha,u',h₀,hm]

def fanCeiling (_ : PriceRun S B) (J : Finset (Piece n)) : ℝ :=
  0.049*((q.fanCuts J).card:ℝ) + 0.365*(((q.marked J \ q.isolates J).card):ℝ) +
    0.418*(q.cycles J:ℝ) - 0.595*(q.spare (B.heavy J) J:ℝ) -
    0.074*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) -
    0.200*(((q.isolates J ∩ q.marked J).card):ℝ)

def fanTest (J : Finset (Piece n)) : Prop :=
  0 < P.fanCeiling J ∧
    (q.cycles J = 0 → (q.marked J \ q.isolates J).card = 0 →
      2 ≤ (q.fanCuts J).card ∧
        ((q.heavyClasses (B.heavy J) J).card = 1 → 13 ≤ (q.fanCuts J).card))

theorem fan_positive (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) :
    P.localGap A G J ≤ P.fanCeiling J + q.cutDeficit J ∧ P.fanTest J := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have non := q.cutDeficit_nn (mem_filter.mp hj).1
  have h : 0 < P.localGap A G J := non.trans_lt price
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have lim : P.localGap A G J ≤ P.fanCeiling J + q.cutDeficit J := by
    unfold fanCeiling
    linarith only [P.fan_limit A G hx hq hs hsat hr]
  have h₀ : 0 < P.fanCeiling J := by linarith only [price,lim]
  refine ⟨lim,h₀,?_⟩
  intro noCycle noMarks
  have act : 0 < P.offPathUnits A G J := by
    by_contra! zero
    have old := P.offPath_limit A G hx hq hs hf hsat hp J
    rw [Nat.eq_zero_of_le_zero zero,Nat.cast_zero,mul_zero,mul_zero] at old
    exact pos.not_ge old
  have ne := (P.offPath_support A G act).2.1
  have classes := q.classes_positive hr.2.1 (B.heavy J)
  have room := q.classes_bound hr.1 (B.basis J (mem_filter.mp hj).1) (q.relevant_two hr)
  rw [fanCeiling,noCycle,noMarks,Nat.cast_zero] at h₀
  have hm := Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card
  have u : (1:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by exact_mod_cast classes
  have ha : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj (B.basis J (mem_filter.mp hj).1) (q.relevant_two hr))
  have one (eq : (q.heavyClasses (B.heavy J) J).card = 1) : 13 ≤ (q.fanCuts J).card := by
    have ha' : (1:ℝ) ≤ (q.spare (B.heavy J) J:ℝ) := by
      exact_mod_cast (show 1 ≤ q.spare (B.heavy J) J by unfold spare; omega)
    by_contra! hsmall
    have small : ((q.fanCuts J).card:ℝ) ≤ 12 := by
      exact_mod_cast (show (q.fanCuts J).card ≤ 12 by omega)
    linarith only [small,ha',u,h₀,hm]
  refine ⟨?_,one⟩
  by_cases eq : (q.heavyClasses (B.heavy J) J).card = 1
  · exact le_trans (by decide : 2 ≤ 13) (one eq)
  have u' : (2:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by
    exact_mod_cast (show 2 ≤ (q.heavyClasses (B.heavy J) J).card by omega)
  by_contra! hsmall
  have small : ((q.fanCuts J).card:ℝ) ≤ 1 := by
    exact_mod_cast (show (q.fanCuts J).card ≤ 1 by omega)
  linarith only [small,ha,u',h₀,hm]

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def BusyPriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 88 < n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
    ∀ K : Labels (n+1), IsKruskal (-c) K →
    L.rootReserve hc (Fin.last n) < 0.086 * (∑ e ∈ K, Grid.basePrice D.u (c e)) →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) →
      P.guaranteedPrice hc (Fin.last n) K W < (∑ e ∈ K, c e) + lpCost c x / 2 →
      ∀ (a : Played P W) (t : a.Tracking),
      t.BidStrategy →
      (Column.v:ℝ)*L.rootReserve hc (Fin.last n) + P.rankCredit < a.shortfallTotal →
      a.signedReserve K hc (Fin.last n) < a.shortfallTotal →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).busyTest J ∧ (P.search R).fanTest J) →
      7.507 < a.circuitLoad →
      150140 < a.circuitUnitsTotal →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        0 < (P.search R).circuitCount (a.dirs R) (a.pairs.earlier R) J) →
      7.507 < a.splitLoad →
      30028 < a.splitUnitsTotal →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        0 < (P.search R).cutCount (a.dirs R) (a.pairs.earlier R) J) →
      7.507 < a.ticketLoad →
      7507 < 53*a.offPathCount + 418*a.cycleCountTotal →
      (a.cycleCountTotal = 0 → 142 ≤ a.offPathCount) →
      7.507 < a.branchLoad →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).branchTest J) →
      7.507 < a.innerLoad →
      36 ≤ a.hardInnerCount →
      18 ≤ a.hardContactCount →
      7.507 < a.outerLoad →
      26 ≤ a.offPathCount →
      7.507 < a.uncoveredLoad →
        a.afterBridges ≤ t.retainedReserve K hc (Fin.last n)

theorem pathEstimates_of_busy_price (price : BusyPriceComparison) : PathEstimates := by
  apply pathEstimates_of_circuit_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner count cont
    weighted outer large
  refine price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    ?_ circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner count cont
    weighted outer large
  intro R J pos
  exact ⟨((P.search R).busy_positive (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
    (a.funded R) (hb.saturated R) (hb.parallel R) pos).2,
    ((P.search R).fan_positive (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (hb.saturated R) (hb.parallel R) pos).2⟩

end Manuscript
end Reservations
#print axioms Reservations.Manuscript.pathEstimates_of_busy_price
