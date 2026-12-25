import Reservations.PathAdvanceBranchMarked
import Reservations.PathAdvanceOffBalance

/-!
# Restricting the remaining comparison using signed branch prices

The two previous per-block bounds and the signed branch estimate are
applied simultaneously. The latter deducts the actual cut deficit.
The numeric support test applies to every positive shortfall, including
blocks with cycles and blocks with marks on both kinds of terminals.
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



def branchCeiling (_ : PriceRun S B) (J : Finset (Piece n)) : ℝ :=
  0.049*((q.isolates J).card:ℝ) + 0.365*(((q.marked J \ q.isolates J).card):ℝ) +
    0.418*(q.cycles J:ℝ) - 0.742*(q.spare (B.heavy J) J:ℝ) -
    0.368*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) -
    0.200*(((q.isolates J ∩ q.marked J).card):ℝ)

def branchWeight (J : Finset (Piece n)) :=
  min (P.hardWeight A G J) (max 0 (P.branchCeiling J - q.cutDeficit J))

def branchTest (J : Finset (Piece n)) : Prop :=
  q.cutDeficit J < P.branchCeiling J ∧
    (q.cycles J = 0 → (q.marked J \ q.isolates J).card = 0 →
      8 ≤ (q.isolates J).card ∧
        ((q.heavyClasses (B.heavy J) J).card = 1 → 16 ≤ (q.isolates J).card))

theorem branch_positive (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) :
    P.localGap A G J ≤ P.branchCeiling J ∧ P.branchTest J := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have non := q.cutDeficit_nn (mem_filter.mp hj).1
  have h : 0 < P.localGap A G J := non.trans_lt price
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have lim : P.localGap A G J ≤ P.branchCeiling J := by
    unfold branchCeiling
    linarith only [P.marked_cycle_limit A G hx hq hs hsat hr]
  refine ⟨lim,price.trans_le lim,?_⟩
  intro noCycle noMarks
  have act : 0 < P.offPathUnits A G J := by
    by_contra! zero
    have old := P.offPath_limit A G hx hq hs hf hsat hp J
    rw [Nat.eq_zero_of_le_zero zero,Nat.cast_zero,mul_zero,mul_zero] at old
    exact pos.not_ge old
  have ne := (P.offPath_support A G act).2.1
  have classes := q.classes_positive hr.2.1 (B.heavy J)
  have room := q.classes_bound hr.1 (B.basis J (mem_filter.mp hj).1) (q.relevant_two hr)
  have h₀ : 0 < P.branchCeiling J := h.trans_le lim
  rw [branchCeiling,noCycle,noMarks,Nat.cast_zero] at h₀
  have hm := Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card
  have u : (1:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by exact_mod_cast classes
  have ha : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj (B.basis J (mem_filter.mp hj).1) (q.relevant_two hr))
  have one (eq : (q.heavyClasses (B.heavy J) J).card = 1) : 16 ≤ (q.isolates J).card := by
    have ha' : (1:ℝ) ≤ (q.spare (B.heavy J) J:ℝ) := by
      exact_mod_cast (show 1 ≤ q.spare (B.heavy J) J by unfold spare; omega)
    by_contra! hsmall
    have small : ((q.isolates J).card:ℝ) ≤ 15 := by
      exact_mod_cast (show (q.isolates J).card ≤ 15 by omega)
    linarith only [small,ha',u,h₀,hm]
  refine ⟨?_,one⟩
  by_cases eq : (q.heavyClasses (B.heavy J) J).card = 1
  · exact le_trans (by decide : 8 ≤ 16) (one eq)
  have u' : (2:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by
    exact_mod_cast (show 2 ≤ (q.heavyClasses (B.heavy J) J).card by omega)
  by_contra! hsmall
  have small : ((q.isolates J).card:ℝ) ≤ 7 := by
    exact_mod_cast (show (q.isolates J).card ≤ 7 by omega)
  linarith only [small,ha,u',h₀,hm]

theorem branchWeight_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (J : Finset (Piece n)) :
    P.shortfall A G J ≤ R.price*(Column.v:ℝ)*P.branchWeight A G J := by
  have pr := mul_nonneg (show 0 ≤ R.price from (d.positive _).le) v_pos.le
  rw [branchWeight,mul_min_of_nonneg _ _ pr]
  refine le_min (P.hardWeight_limit A G hx hq hs hf hsat hp J) ?_
  rcases le_or_gt (P.shortfall A G J) 0 with small|pos
  · exact small.trans (mul_nonneg pr (le_max_left _ _))
  have lim := (P.branch_positive A G hx hq hs hf hsat hp pos).1
  obtain ⟨hj,active,_,_⟩ := P.shortfall_support A G hx pos
  refine (sub_le_self _ (P.extraBid_nn A G J _)).trans ?_
  rw [requested,ite_eq_left (And.intro hj active)]
  exact (sub_le_self _ (mul_nonneg (d.positive R.level).le
    (add_nonneg (P.rebateAt_nn hx J) (P.softMargin_nn A G J)))).trans
    (mul_le_mul_of_nonneg_left ((sub_le_sub lim le_rfl).trans (le_max_right _ _)) pr)

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def branchTotal (R) := ∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).branchWeight (a.dirs R) (a.pairs.earlier R) J

def branchLoadAt (R) := max 0
  (a.branchTotal R -
    ((P.search R).rankSaving/(Column.v:ℝ) +
      ((P.bases.optimized R).coverAt - (L.localPlan R).activeCut)))

def branchLoad := ∑ R, a.branchLoadAt R


namespace Tracking
variable {a} (t : a.Tracking)

theorem shortfall_branch (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy) :
    a.shortfallTotal ≤
      (Column.v:ℝ)*(a.branchLoad*Schedules.priceCeiling hc d r) + P.rankCredit +
        (Column.v:ℝ)*(P.coverCredit-a.usedCover) := by
  rw [shortfallTotal,branchLoad,sum_mul,mul_sum,rankCredit,P.coverCredit_eq,usedCover,
    ← sum_sub_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  have pr : 0 ≤ R.price := (d.positive _).le
  let Q := P.search R
  let D := a.dirs R
  let G := a.pairs.earlier R
  have init : (∑ J ∈ (L.localPlan R).blocks.blocks, Q.shortfall D G J) ≤
      (∑ J ∈ (L.localPlan R).cyclic, Q.shortfall D G J) := by
    rw [← sum_sdiff (show (L.localPlan R).cyclic ⊆ (L.localPlan R).blocks.blocks from filter_subset _ _)]
    apply add_le_of_nonpos_left
    exact sum_nonpos fun J hj => le_of_not_gt fun pos =>
      (mem_sdiff.mp hj).2 (Q.shortfall_support D G hx pos).1
  refine init.trans (le_trans (sum_le_sum fun J _ =>
    Q.branchWeight_limit D G hx (full R) (ordinary L R) (a.funded R) (h.saturated R)
      (h.parallel R) J) ?_)
  have total : (∑ J ∈ (L.localPlan R).cyclic, Q.branchWeight D G J) = a.branchTotal R := rfl
  rw [← mul_sum,total]
  have hl : 0 ≤ a.branchLoadAt R := le_max_left _ _
  have amount : a.branchTotal R ≤
      a.branchLoadAt R + ((P.search R).rankSaving/(Column.v:ℝ) +
        ((P.bases.optimized R).coverAt - (L.localPlan R).activeCut)) :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  have charge := mul_le_mul_of_nonneg_left amount (mul_nonneg pr v_pos.le)
  rw [mul_add,mul_add,mul_assoc R.price (Column.v:ℝ) (_ / _),mul_div_cancel₀ _ v_pos.ne'] at charge
  have regions := mul_le_mul_of_nonneg_left (Schedules.region_le_ceiling hc r R)
    (mul_nonneg v_pos.le hl)
  linarith only [charge,regions]

theorem branch_large (hc : IsMetric c) (r : Fin n) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy)
    (expensive : a.signedReserve K hc r < a.shortfallTotal) : 7.507 < a.branchLoad := by
  by_contra! small
  have h₀ := (mul_le_mul_of_nonneg_right small (Schedules.ceiling_nonneg hc d r)).trans
    (L.reserve_amount hc r)
  exact expensive.not_ge ((t.shortfall_branch hc r full h).trans
    ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ v_pos.le) le_rfl) le_rfl).trans
      (t.reserve_floor hc r unit ht full h)))

end Tracking
end Reservations.Grid.PriceFamily.Played

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking


def BranchPriceComparison : Prop :=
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


theorem pathEstimates_of_branch_price (price : BranchPriceComparison) : PathEstimates := by
  apply pathEstimates_of_separator_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost inner
    count cont weighted outer large
  have h₀ := t.branch_large hc (Fin.last n) unit ht full hb cost
  exact price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost h₀
    (fun R J pos => ((P.search R).branch_positive (a.dirs R) (a.pairs.earlier R)
      hx (full R) (ordinary L R) (a.funded R) (hb.saturated R) (hb.parallel R) pos).2)
    inner count cont weighted outer large

end Manuscript
end Reservations
#print axioms Reservations.Manuscript.pathEstimates_of_branch_price
