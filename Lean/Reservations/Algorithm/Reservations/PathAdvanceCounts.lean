import Reservations.PathAdvanceSize
import Reservations.PathAdvanceReceipt
import Reservations.PathAdvanceBaseline
import Reservations.PathAdvanceBidPrice

/-!
# §6.7. A signed comparison that allows positive pendant charges

Unmarked paths of any length are paid per exceptional leaf. Up through
seven failures, a single unit suffices for the entire block. The count
uses only isolates satisfying the full pending-leaf conditions. It is
capped by one quarter of failures and one third of the isolates. The other positive terms need at least five terminals and
either a mark or at least eight failures off this path case.

The signed comparison keeps all negative local contributions and the unused root allowance.
The count criterion first pays charges using the surplus of the actual
search and the precise covering tree cost in each region. It can handle any number of fully funded regions.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def pendingLeaves (J) := (q.isolates J).filter fun W =>
  ∃ U, q.PendingLeaf (B.heavy J) (q.portion P.tree J) J U W

def leafUnits (J : Finset (Piece n)) : ℕ :=
  if 0 < P.localGap A G J ∧ (q.marked J).card = 0 ∧
      (q.terminals J).card = (q.isolates J).card+2 ∧ P.PathPending J then
    min (P.pendingLeaves J).card (min (P.failures J / 4) ((q.isolates J).card / 3))
  else 0

def outsideSupport (J : Finset (Piece n)) : Prop :=
  P.BoundedSupport A G J ∧ 5 ≤ (q.terminals J).card ∧ P.failureSupport J ∧
    (0 < (q.marked J).card ∨
      ((q.terminals J).card ≠ (q.isolates J).card+2 ∧ 8 ≤ P.failures J))

def outsideGap (J) :=
  if P.outsideSupport A G J then P.localGap A G J else min (P.localGap A G J) 0

def outsideUnits (J : Finset (Piece n)) : ℕ :=
  if P.outsideSupport A G J ∧ 0 < P.localGap A G J then (q.isolates J).card else 0

theorem outside_cap (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) :
    P.outsideGap A G J ≤ 0.300*(P.outsideUnits A G J:ℝ) := by
  have hn : 0 ≤ 0.300*(P.outsideUnits A G J:ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  rw [outsideGap]
  split
  next out =>
    rcases le_or_gt (P.localGap A G J) 0 with h|h
    · exact h.trans hn
    rw [outsideUnits,ite_eq_left (And.intro out h)]
    exact P.isolate_cap A G hx hq hs hf hsat hp hj h out.2.1
  exact (min_le_right _ _).trans hn

theorem pending_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) (ht : (q.terminals J).card = (q.isolates J).card+2) :
    P.localGap A G J ≤ 0.019071*(P.leafUnits A G J:ℝ) := by
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have g : q.TwoPoles J := ⟨hr,ht,by have := r.multiple; omega⟩
  have hb := (mem_filter.mp hj).1
  have b : q.Straight (B.heavy J) (q.portion P.tree J) J :=
    ⟨g,by rw [g.rank,r.prior.shape.poles g],B.basis J hb,
      q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  have pending := P.pending_path A G hx hq hs hsat h hm b
  rw [leafUnits,ite_eq_left (And.intro h ⟨hm,ht,pending⟩)]
  refine le_trans (le_add_of_nonneg_right (mul_nonneg qe_nonneg (q.hard_nn hx J))) ?_
  obtain ⟨M⟩ := b.has_batch
  have sub : M.claims ⊆ P.pendingLeaves J := by
    intro W hw
    obtain ⟨U,_,_,hw'⟩ := M.claim_at hx hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,U,hw'⟩
  have h₁ : 4*M.chargedLeaves ≤ P.failures J := (M.charged_limits hx).1
  have h₂ := (M.charged_limits hx).2
  have bound : M.chargedLeaves ≤ min (P.pendingLeaves J).card
      (min (P.failures J / 4) ((q.isolates J).card / 3)) :=
    le_min ((min_le_left _ _).trans (card_le_card sub)) (le_min (by omega) (by omega))
  rw [mul_comm (0.019071:ℝ)]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg MissBatch.rate_constants.2.2.2
    (M.free_nn hx))) ((P.charged_price A G M hx hq hs hsat hm).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (by norm_num)))

theorem outside_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) :
    P.localGap A G J ≤ P.outsideGap A G J + 0.019071*(P.leafUnits A G J:ℝ) := by
  have hn : 0 ≤ 0.019071*(P.leafUnits A G J:ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  rw [outsideGap]
  split
  · exact le_add_of_nonneg_right hn
  next outside =>
    rcases le_or_gt (P.localGap A G J) 0 with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right hn
    rw [min_eq_right h.le,zero_add]
    have hb := P.bounded_of_pos A G hx hq hs hf hsat hp hj h
    have h₅ := P.five_of_positive A G hx hq hs hf hsat hp hj h
    have test := P.failures_of_positive A G hx hq hs hf hsat hp hj h
    have hm : (q.marked J).card = 0 := Nat.eq_zero_of_not_pos fun hm =>
      outside ⟨hb,h₅,test,.inl hm⟩
    refine P.pending_bound A G hx hq hs hf hsat hp hj h hm ?_
    by_contra ne
    have small : P.failures J ≤ 7 := by
      by_contra! large
      exact outside ⟨hb,h₅,test,.inr ⟨ne,large⟩⟩
    exact ne (hb.1.short hm small).1.g.size

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def leafCountAt (R) := ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).leafUnits (a.dirs R) (a.pairs.earlier R) J

def outsideCountAt (R) := ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).outsideUnits (a.dirs R) (a.pairs.earlier R) J
def outsideCount := ∑ R, a.outsideCountAt R
def leafCount := ∑ R, a.leafCountAt R
def leafWeight := ∑ R, R.price*(a.leafCountAt R:ℝ)
def outsideTotal := ∑ R, R.price*∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).outsideGap (a.dirs R) (a.pairs.earlier R) J

def uncoveredLoadAt (R) := max 0
  (0.300*(a.outsideCountAt R:ℝ) + 0.019071*(a.leafCountAt R:ℝ) -
    ((P.search R).rankSaving/(Column.v:ℝ) + (P.bases.optimized R).coverAt))

def uncoveredLoad := ∑ R, a.uncoveredLoadAt R

theorem uncoveredLoad_le :
    a.uncoveredLoad ≤ 0.300*(a.outsideCount:ℝ) + 0.019071*(a.leafCount:ℝ) := by
  rw [uncoveredLoad,outsideCount,leafCount,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun R _ => max_le ?_ (sub_le_self _ (add_nonneg (div_nonneg
    ((P.search R).rankSaving_nn hx) v_pos.le) ((P.bases.optimized R).coverAt_nn hx)))
  exact add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem leaf_weight_le (hc : IsMetric c) (r : Fin n) :
    a.leafWeight ≤ (a.leafCount:ℝ)*Schedules.priceCeiling hc d r := by
  rw [leafCount,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun R _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Schedules.region_le_ceiling hc r R) (Nat.cast_nonneg _)

theorem outside_nonpos
    (price : ∀ R J, J ∈ (L.localPlan R).cyclic →
      (P.search R).outsideSupport (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0) :
    a.outsideTotal ≤ 0 := by
  refine sum_nonpos fun R _ => mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
    (sum_nonpos fun J hj => ?_)
  rw [PriceRun.outsideGap]
  split
  next h => exact price R J hj h
  exact min_le_right _ _

namespace Tracking
variable {a} (t : a.Tracking)

theorem bridges_load (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy) :
    a.afterBridges ≤ a.uncoveredLoad*Schedules.priceCeiling hc d r +
      (P.rankCredit/(Column.v:ℝ) + P.coverCredit) := by
  rw [afterBridges,uncoveredLoad,sum_mul,rankCredit,sum_div,P.coverCredit_eq,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  have hl : 0 ≤ a.uncoveredLoadAt R := le_max_left _ _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (Schedules.region_le_ceiling hc r R) hl) le_rfl)
  rw [mul_comm (a.uncoveredLoadAt R), mul_div_assoc,← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  refine le_trans ?_ (sub_le_iff_le_add.mp (le_max_right (0:ℝ)
    (0.300*(a.outsideCountAt R:ℝ) + 0.019071*(a.leafCountAt R:ℝ) -
      ((P.search R).rankSaving/(Column.v:ℝ) + (P.bases.optimized R).coverAt))))
  rw [outsideCountAt,leafCountAt,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun J hj => le_trans
    ((P.search R).outside_bound (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R) hj) ?_
  exact add_le_add ((P.search R).outside_cap (a.dirs R) (a.pairs.earlier R) hx (full R)
    (ordinary L R) (a.funded R) (h.saturated R) (h.parallel R) hj) le_rfl

theorem available_of_load (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy)
    (limit : a.uncoveredLoad ≤ 7.507) :
    a.afterBridges ≤ a.availableReserve hc r + P.coverCredit := by
  refine (t.bridges_load hc r full h).trans ?_
  rw [← add_assoc]
  refine add_le_add (le_trans ?_ (t.reserve_with_rank hc r full h)) le_rfl
  exact add_le_add ((mul_le_mul_of_nonneg_right limit (Schedules.ceiling_nonneg hc d r)).trans
    (L.reserve_amount hc r)) le_rfl

theorem bridges_split (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy) :
    a.afterBridges ≤ a.outsideTotal + 0.019071*a.leafWeight := by
  unfold afterBridges Played.outsideTotal leafWeight leafCountAt
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm (0.019071:ℝ),← mul_add,Nat.cast_sum]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun J hj =>
    (P.search R).outside_bound (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R) hj

theorem outside_count_bound (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy) :
    a.outsideTotal ≤ 0.300*(a.outsideCount:ℝ)*Schedules.priceCeiling hc d r := by
  rw [Played.outsideTotal,outsideCount,Nat.cast_sum,mul_sum,sum_mul]
  refine sum_le_sum fun R _ => ?_
  rw [mul_comm]
  refine mul_le_mul ?_ (Schedules.region_le_ceiling hc r R) (d.positive R.level).le
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  rw [outsideCountAt,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun J hj =>
    (P.search R).outside_cap (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R) hj

theorem priced_of_counts (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy)
    (limit : 0.300*(a.outsideCount:ℝ) + 0.019071*(a.leafCount:ℝ) ≤ 7.507) :
    t.priced hc r := by
  apply t.priced_of_reserve hc r full h
  refine (t.bridges_split full h).trans (le_trans ?_ (L.reserve_amount hc r))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right limit (Schedules.ceiling_nonneg hc d r))
  rw [add_mul,mul_assoc (0.019071:ℝ)]
  exact add_le_add (t.outside_count_bound hc r full h)
    (mul_le_mul_of_nonneg_left (a.leaf_weight_le hc r) (by norm_num))

theorem priced_of_leaf_count (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy)
    (count : a.leafCount ≤ 393) (rest : a.outsideTotal ≤ 0) : t.priced hc r := by
  apply t.priced_of_reserve hc r full h
  refine (t.bridges_split full h).trans ((add_le_of_nonpos_left rest).trans ?_)
  refine le_trans ?_ (L.reserve_393 hc r)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((a.leaf_weight_le hc r).trans ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (Schedules.ceiling_nonneg hc d r)

end Tracking
end Grid.PriceFamily.Played
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.bridges_split
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.available_of_load
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.priced_of_counts
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.priced_of_leaf_count
