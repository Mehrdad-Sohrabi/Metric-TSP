import Reservations.PathAdvanceBid
import Reservations.PathAdvanceRank
import Reservations.PathAdvanceExchange
import Reservations.PathAdvanceSwitch

/-!
# §6.7. Paying the outstanding charge from a single adaptive play

After the exact covering deficit the requested amount is zero in every
well-funded block. Any successful response pays its extra amount through
the signed soft score, so the only remaining positive costs require
both a small covering deficiency and a failed replacement.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global Route
open Paths.Polygon.Problem (α)
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem shortfall_rebate (hx : x ∈ subtourLP n) (positive : 0 < P.shortfall A G J) :
    J ∈ q.cyclic ∧ q.active J ∧
    P.rebateAt J + P.softMargin A G J < (Column.v:ℝ)*(P.localGap A G J - q.cutDeficit J) := by
  have h : 0 < P.requested A G J := positive.trans_le
    (sub_le_self _ (P.extraBid_nn A G J _))
  rw [requested,sub_pos] at h
  split at h
  next yes =>
    rw [mul_assoc] at h
    exact ⟨yes.1,yes.2,lt_of_mul_lt_mul_left h (d.positive R.level).le⟩
  exact (h.not_ge (mul_nonneg (d.positive R.level).le (add_nonneg (P.rebateAt_nn hx J)
    (P.softMargin_nn A G J)))).elim

theorem shortfall_support (hx : x ∈ subtourLP n) (positive : 0 < P.shortfall A G J) :
    J ∈ q.cyclic ∧ q.active J ∧ q.cutDeficit J < P.localGap A G J ∧
      ¬ P.accepts A G J (P.request A G J) := by
  obtain ⟨hj,active,hr⟩ := P.shortfall_rebate A G hx positive
  refine ⟨hj,active,?_,fun h => positive.not_ge (P.shortfall_paid A G h)⟩
  exact sub_pos.mp (pos_of_mul_pos_right ((add_nonneg (P.rebateAt_nn hx J)
    (P.softMargin_nn A G J)).trans_lt hr) v_pos.le)

theorem load_of_shortfall (hx : x ∈ subtourLP n) (positive : 0 < P.shortfall A G J)
    {I : Finset (Piece n)} (hi : I ⊆ J) (hn : (J \ I).Nonempty) :
    (I.card:ℝ) < P.localGap A G J + (∑ U ∈ I, q.loadIn J U) := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx positive
  exact sub_lt_iff_lt_add.mp
    ((q.cut_loading hx (q.blocks.sub _ (mem_filter.mp hj).1) hi hn).trans_lt price)

theorem child_of_shortfall (hx : x ∈ subtourLP n) (positive : 0 < P.shortfall A G J)
    {U : Piece n} (hu : U ∈ J) :
    1 < P.localGap A G J + q.loadIn J U := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx positive
  exact sub_lt_iff_lt_add.mp ((q.cut_at_child hx (mem_filter.mp hj).1 hu).trans_lt price)

theorem no_alternate_tree (hx : x ∈ subtourLP n) (positive : 0 < P.shortfall A G J)
    (no : ¬(J ∩ A.edits G).Nonempty)
    {H : Labels q.final.card} {l : Label q.final.card → Label n} (tree : q.OnTree H J l) :
    (∑ i ∈ q.portion P.tree J, (c (P.labels i) + P.surchargeAt i)) <
      (∑ i ∈ H, (c (l i) + R.price*S.tracking (l i))) +
        R.price*P.bestOffer A G J + P.request A G J :=
  lt_of_not_ge fun price => (P.shortfall_support A G hx positive).2.2.2
    (P.accepts_tree A G hx no tree (P.request_nn A G J) price)

theorem no_cheap_edge (hx : x ∈ subtourLP n) (positive : 0 < P.shortfall A G J)
    (no : ¬(J ∩ A.edits G).Nonempty)
    {e p : Label q.final.card} (he : e ∈ q.portion P.tree J)
    (hp : p ∈ q.blockEdges J \ q.portion P.tree J)
    (across : ¬Paths.Search.joined ((q.portion P.tree J).erase e) p)
    {b : Label n} (hb : b ∈ Paths.Search.labels q.U p) :
    c (P.labels e) + P.surchargeAt e <
      c b + R.price*S.tracking b + P.extraTracking J e +
        R.price*P.bestOffer A G J + P.request A G J := by
  obtain ⟨hj,_,_,failed⟩ := P.shortfall_support A G hx positive
  exact lt_of_not_ge fun price => failed (P.accepts_exchange A G hx
    (mem_filter.mp hj).1 no he hp across hb (P.request_nn A G J) price)

theorem no_cheap_switch (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full) (shares : A.AllShares)
    (positive : 0 < P.shortfall A G J) :
    ∃ D : P.Decision A G J,
      R.price*P.improved A G J ≤ D.earned ∧
      R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*D.ends ≤ D.earned ∧
      ∀ old new keep, (Alternative.ofDecision D).Switch old new keep →
        cost c old + cost (fun b => R.price*S.tracking b) old <
          cost c new + cost (fun b => R.price*S.tracking b) new + P.request A G J := by
  obtain ⟨hj,_,_,failed⟩ := P.shortfall_support A G hx positive
  obtain ⟨D,base,soft⟩ := P.respond_soft A G hc hx hq shares (mem_filter.mp hj).1
  exact ⟨D,base,soft,fun _ _ _ h => lt_of_not_ge fun price =>
    failed (h.accepts (P.request_nn A G J) base soft price)⟩

theorem request_cut (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel) :
    (Column.v:ℝ)*(R.price * ∑ J ∈ q.cyclic, P.localGap A G J) ≤
      (Column.v:ℝ)*(R.price*q.activeCut) +
        R.price*(P.rebate + ∑ J ∈ q.blocks.blocks, P.softMargin A G J) +
        (∑ J ∈ q.blocks.blocks, P.requested A G J) := by
  have price : 0 ≤ R.price := (d.positive R.level).le
  have he : (∑ J ∈ q.blocks.blocks, P.requested A G J) =
      (∑ J ∈ q.cyclic, if q.active J then
        R.price*(Column.v:ℝ)*(P.localGap A G J - q.cutDeficit J) else 0) -
      R.price*(P.rebate + ∑ J ∈ q.blocks.blocks, P.softMargin A G J) := by
    rw [rebate,← sum_add_distrib,mul_sum]
    unfold requested
    rw [sum_sub_distrib,cyclic,sum_filter]
    refine congrArg (· - _) (sum_congr rfl fun J hj => ?_)
    by_cases ha : q.active J <;> simp [ha,hj]
  rw [he,add_assoc,add_comm (R.price*(P.rebate + _)),sub_add_cancel]
  rw [activeCut,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun J hj => ?_
  by_cases active : q.active J
  · rw [ite_eq_left active,ite_eq_left active]
    exact le_of_eq (by ring)
  have paid : P.localGap A G J ≤ 0 := le_of_not_gt fun h =>
    active (P.open_of_pos A G hx hq hs hf hsat hp hj h).1.1
  rw [ite_eq_right active,ite_eq_right active,mul_zero,mul_zero,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos v_pos.le (mul_nonpos_of_nonneg_of_nonpos price paid)

theorem request_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel) (C : q.BlockTrees) :
    (Column.v:ℝ)*(R.price * ∑ J ∈ q.cyclic, P.localGap A G J) ≤
      (Column.v:ℝ)*(R.price*C.coverAt) +
        R.price*(P.rebate + ∑ J ∈ q.blocks.blocks, P.softMargin A G J) +
        (∑ J ∈ q.blocks.blocks, P.requested A G J) := by
  have price : 0 ≤ R.price := (d.positive R.level).le
  refine (P.request_cut A G hx hq hs hf hsat hp).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (C.coverAt_cut hx) price) v_pos.le) le_rfl) le_rfl

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def shortfallTotal := ∑ R, ∑ J ∈ (L.localPlan R).blocks.blocks,
  (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J

def marginTotal := ∑ R, R.price * ∑ J ∈ (L.localPlan R).blocks.blocks,
  (P.search R).softMargin (a.dirs R) (a.pairs.earlier R) J

def usedCover (_a : Played P W) := ∑ R, R.price*(L.localPlan R).activeCut

theorem usedCover_le : a.usedCover ≤ P.coverCredit := by
  rw [P.coverCredit_eq]
  exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
    ((P.bases.optimized R).coverAt_cut hx) (d.positive R.level).le

namespace Tracking
variable {a} (t : a.Tracking)

theorem margin_exact (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full)
    (h : t.SoftStrategy) :
    a.marginTotal = P.chordSaving + α*P.middleTotal - a.afterSoft := by
  unfold marginTotal afterSoft PriceFamily.chordSaving PriceFamily.middleTotal
    PriceFamily.previousMargin
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun R _ => ?_
  rw [mul_left_comm α R.price,← mul_add,← (P.search R).offset_total,
    ← mul_sub,← sum_sub_distrib]
  refine congrArg (R.price * ·) (sum_congr rfl fun J hj => ?_)
  rw [PriceRun.softMargin,max_eq_right]
  apply sub_nonneg.mpr
  by_cases hp : 0 < (P.search R).softGap (a.dirs R) (a.pairs.earlier R) J
  · exact t.gain_paid hc full h R J hj ((P.search R).uncovered_of_pos (a.dirs R)
      (a.pairs.earlier R) hx (full R) (h.shares R) hj (hp.trans_le
        ((P.search R).soft_le (a.dirs R) (a.pairs.earlier R) J)))
  exact (not_lt.mp hp).trans ((P.search R).offset_nn hx J)

theorem bridges_cut (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy) :
    (Column.v:ℝ)*a.afterBridges ≤
      (Column.v:ℝ)*a.usedCover + P.rebateCredit + a.marginTotal + a.shortfallTotal + t.softCredit := by
  have price := sum_le_sum (s:=univ) fun R _ =>
    (P.search R).request_cut (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (h.saturated R) (h.parallel R)
  have bids := t.after_bids h
  rw [afterBridges,usedCover,rebateCredit,marginTotal,shortfallTotal,softCredit]
  unfold bidAt at bids
  simp only [PriceRun.shortfall,mul_add,mul_sum,sum_sub_distrib,sum_add_distrib] at *
  linarith only [price,bids]

theorem bridges_shortfall (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy) :
    (Column.v:ℝ)*a.afterBridges ≤
      (Column.v:ℝ)*P.coverCredit + P.rebateCredit + a.marginTotal + a.shortfallTotal + t.softCredit := by
  linarith only [t.bridges_cut full h,mul_le_mul_of_nonneg_left a.usedCover_le v_pos.le]

theorem retained_of_shortfall (hc : IsMetric c) (r : Fin n)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.BidStrategy)
    (small : a.shortfallTotal ≤ (Column.v:ℝ)*L.rootReserve hc r + P.rankCredit) :
    a.afterBridges ≤ t.retainedReserve K hc r := by
  have reserve : L.rootReserve hc r +
      (P.rankCredit + P.rebateCredit + a.marginTotal)/(Column.v:ℝ) ≤ a.availableReserve hc r := by
    have credit : P.rankCredit + P.rebateCredit ≤ a.searchSurplus :=
      le_sub_iff_add_le'.mpr (P.rank_total_price full a.dirs a.funded a.pairs.earlier)
    rw [t.margin_exact hc full h.soft]
    refine add_le_add ?_ (div_le_div_of_nonneg_right
      (add_le_add (credit.trans (le_add_of_nonneg_right a.openingSurplus_nn)) le_rfl) v_pos.le)
    unfold Schedules.rootReserve freeLocal Schedules.pressureSpent
    linarith only [L.pressure_at_top]
  have roll := mul_le_mul_of_nonneg_left reserve v_pos.le
  rw [mul_add,mul_div_cancel₀ _ v_pos.ne'] at roll
  have hb : 0 ≤ budgetCredit P K := sub_nonneg.mpr (P.price_budget hc unit ht)
  have he : 0 ≤ a.exchangeCredit K := le_max_left _ _
  apply le_of_mul_le_mul_left _ v_pos
  rw [retainedReserve,mul_add (Column.v:ℝ) (_ + _) (_ / _),mul_div_cancel₀ _ v_pos.ne']
  linarith only [small,t.bridges_shortfall full h,roll,hb,he,
    mul_nonneg v_pos.le (a.treeCredit_nn hc r full h.saturated),
    mul_nonneg v_pos.le a.editCredit_nn]

end Tracking
end Grid.PriceFamily.Played
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.no_alternate_tree
#print axioms Reservations.Bands.Region.Schedule.PriceRun.no_cheap_switch
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.retained_of_shortfall
