import Reservations.PathAdvanceEndPrice

/-!
# An acyclic shortfall needs an unmarked isolate

At marked isolates the forward charges alone fit their height
increments. Thus when all isolates are marked, the direct ranks
are available without any star debt. This pays the residual block
with six isolates and two nontrivial heavy components.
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

namespace BranchBatch
open TracePlan (solo_thirty paired_small_mark)
variable (M : q.BranchBatch H T J)

theorem forward_mark (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ q.marked J) (wi : W ∈ q.isolates J) :
    M.traceFees W ≤ (Paths.Price.ν:ℝ)*q.delta W (usable R.graph J W) := by
  have hj := M.path.rel.1
  let z := q.delta W (usable R.graph J W)
  have nz : 0 ≤ z := (q.mark_delta hx hq hj hw).le
  have low : z ≤ 0.231 := by
    have mark := mul_nonneg Schedule.theta_pos.le (mem_filter.mp hw).2.2.2.2.le
    have bound : Schedule.D₀ ≤ (0.231:ℝ) := by norm_num [Schedule.D₀,Incidence.paperPolicy,Column.f,Column.theta]
    unfold z
    linarith only [mark,bound,q.mark_eq W (usable R.graph J W)]
  have simple (U) (_ : U ∈ M.traceSingles) :
      MissBatch.solo (q.bond q.F U W) ≤ 0.57*q.bond q.F U W := by
    have nn := q.bond_nn hx q.F U W
    linarith only [nn,solo_thirty nn]
  have d (V) (hv : V ∈ M.traceDoubles) : M.doubleFee V W ≤ 0.57*q.bond q.F V W := by
    have nn := q.bond_nn hx q.F V W
    rw [doubleFee]
    split
    · exact paired_small_mark nn
        ((marked_ordinary_bond hx hq hj hw wi (M.sub (M.double_sub hv))).trans low) _
    exact mul_nonneg (by norm_num) nn
  have apart : Disjoint M.traceSingles M.traceDoubles :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 (mem_sdiff.mp hu).1
  have base := marked_bond_sum hx hq hj hw wi
    (union_subset (M.traced_owner.trans M.sub) (M.double_sub.trans M.sub))
  rw [sum_union apart] at base
  have one := sum_le_sum simple
  have two := sum_le_sum d
  rw [← mul_sum] at one two
  unfold traceFees
  unfold z at nz
  linarith only [one,two,base,nz,mul_le_mul_of_nonneg_right turnMark_limits.2.2.1 nz]

theorem forward_height (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.allMarks J + (∑ W ∈ q.isolates J ∩ q.marked J, M.traceFees W) ≤
      1.25*(∑ W ∈ q.marked J, q.height J W) := by
  have hj := M.path.rel
  rw [inter_comm,← filter_mem_eq_inter,sum_filter,allMarks,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun W hw => ?_
  rw [height,markValue,ite_eq_left hw,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  refine add_le_add le_rfl ?_
  by_cases wi : W ∈ q.isolates J
  · rw [ite_eq_left wi,ite_eq_left (show q.active J ∧ q.isolate J W from
      ⟨hj.2.1,(mem_filter.mp wi).2⟩)]
    exact M.forward_mark hx hq hw wi
  rw [ite_eq_right wi]
  split
  · exact mul_nonneg (by linarith only [turnMark_limits.2.2.1]) (q.mark_delta hx hq hj.1 hw).le
  exact le_rfl


variable {B : q.BlockTrees} (N : q.BranchBatch (B.heavy J) T J)

theorem covered_direct (hx : x ∈ subtourLP n) (hq : q.Full)
    (covered : q.isolates J ⊆ q.marked J) :
    (∑ W ∈ q.isolates J, N.traceFees W) + q.allMarks J ≤
      B.completionCap J + q.directBudget J +
        (Column.ell:ℝ)*jointFee (q.terminals J).card (q.marked J).card
          (q.isolates J).card (q.heavyClasses (B.heavy J) J).card := by
  have hj := N.path.rel
  have basis := N.path.base
  obtain ⟨o⟩ := q.orientation (B.heavy J) hx hq hj.1
  have paid := o.integrated hx hq hj.1 (B.best J (mem_filter.mp hj.1).1)
    (empty_setting basis) (fun _ => 0)
    (fun _ h => (notMem_empty _ h).elim) (fun _ h => (notMem_empty _ h).elim)
    (jointFee (q.terminals J).card (q.marked J).card (q.isolates J).card
      (q.heavyClasses (B.heavy J) J).card) (fun w _ _ => by
        rw [union_empty]
        exact o.joint_layer_price hj basis w)
  rw [sum_empty,add_zero] at paid
  have height := N.forward_height hx hq
  rw [inter_eq_left.mpr covered] at height
  unfold BlockTrees.completionCap
  linarith only [paid,height]

end BranchBatch

namespace PriceRun
open Step Residual Route Paths.Search
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem uncovered_isolate (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) (zero : q.cycles J = 0) :
    (q.isolates J \ q.marked J).Nonempty := by
  by_contra no
  have empty := not_nonempty_iff_eq_empty.mp no
  have covered := sdiff_eq_empty_iff_subset.mp empty
  have none := card_eq_zero.mpr empty
  have limits := (P.end_restriction A G hx hq hs hf hsat hp pos).2.2.1 zero
  obtain ⟨spare0,_,_,_,shape⟩ := limits (by omega)
  obtain ⟨full,two,six,_⟩ := shape none
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have hb := (mem_filter.mp hj).1
  have h := (q.cutDeficit_nn hb).trans_lt price
  have hr := (P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h).prior.shape.support.shape.focused.rel
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hr,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  have net := P.trace_net A G N zero hx hq hs hsat
  have paid := N.covered_direct hx hq covered
  have ten : (q.terminals J).card = 10 := by unfold spare at spare0; omega
  have lim : (Column.ell:ℝ)*jointFee 10 10 6 2 ≤ 0.151 := by
    norm_num [Column.ell,jointFee,max_def]
  have credit : 0 ≤ ∑ W ∈ q.isolates J, unitVa x W :=
    sum_nonneg fun W hw => q.unitVa_nn_at hx
      (q.blocks.sub _ hb (mem_sdiff.mp (mem_filter.mp hw).1).1)
  rw [full,ten,two,six] at paid
  rw [spare0,two,Int.cast_zero,Nat.cast_ofNat] at net
  linarith only [net,paid,lim,h,credit]

theorem all_isolates_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (zero : q.cycles J = 0) (covered : q.isolates J ⊆ q.marked J) :
    P.shortfall A G J ≤ 0 := by
  by_contra! pos
  obtain ⟨W,hw⟩ := P.uncovered_isolate A G hx hq hs hf hsat hp pos zero
  exact (mem_sdiff.mp hw).2 (covered (mem_sdiff.mp hw).1)

end PriceRun
end Reservations.Bands.Region.Schedule

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def UnmarkedPriceComparison : Prop :=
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
        (L.localPlan R).cycles J = 0 → ((L.localPlan R).isolates J \ (L.localPlan R).marked J).Nonempty) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).endRestriction J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (L.localPlan R).cycles J = 0 →
        (P.search R).twinRestriction J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (L.localPlan R).cycles J = 0 →
        ((L.localPlan R).marked J \ (L.localPlan R).isolates J).Nonempty ∧
        (P.search R).flipLimit (a.dirs R) (a.pairs.earlier R) J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).attachmentRestriction J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).clippedRestriction (a.dirs R) (a.pairs.earlier R) J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).incidenceRestriction (a.dirs R) (a.pairs.earlier R) J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).routeRestriction J) →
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



theorem pathEstimates_of_unmarked_price (price : UnmarkedPriceComparison) : PathEstimates := by
  apply pathEstimates_of_end_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    ends twin flip attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  refine price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    ?_ ends twin flip attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  intro R J pos
  exact (P.search R).uncovered_isolate (a.dirs R) (a.pairs.earlier R) hx (full R)
    (ordinary L R) (a.funded R) (hb.saturated R) (hb.parallel R) pos

end Manuscript
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.all_isolates_paid
#print axioms Reservations.Manuscript.pathEstimates_of_unmarked_price
