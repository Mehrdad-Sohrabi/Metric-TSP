import Reservations.PathAdvanceMixedRank

/-!
# The remaining single heavy class has exactly one spare terminal

In sparse blocks integrate the rank while paying the full mixed fees.
The dense exception with two isolates uses the joint direct rank.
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
namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)
open MissBatch (solo paired betaFacts many_solos double_solos solo_nn)


theorem mixed_double (t z : ℝ) (k : ℕ) :
    1.6*solo z + paired k t ≤ 0.333 := by
  have num : (1+Paths.Global.T)*(2*(Column.f:ℝ)) - ((Column.R:ℝ)-1) +
      1.6*(Paths.Price.eps:ℝ) ≤ 0.333 := by
    norm_num [Paths.Global.T,Paths.Price.T,Paths.Price.eps,Column.R,Column.B,Column.f,
      Column.v,Column.zeta,Column.mu,Column.rho]
  have bound : solo z ≤ (Paths.Price.eps:ℝ) := min_le_left _ _
  refine le_trans (add_le_add le_rfl (MissBatch.paired_le k t)) ?_
  rw [MissBatch.duo,add_max]
  refine max_le ?_ ?_
  · linarith only [bound,MissBatch.mark_coefficients.2.2.2.1]
  linarith only [bound,num,mul_le_mul_of_nonneg_left (min_le_left (2*(Column.f:ℝ)) t)
    tariff_values.2.1]

theorem combined_cap (wi : W ∈ q.isolates J)
    {z : ℝ} (nn : 0 ≤ z) (top : ∀ V ∈ J ∩ q.ordinary, q.bond q.F V W ≤ z) :
    A.combined W ≤ 0.333 := by
  rw [combined,A.fee_total wi]
  by_cases host : ∃ V ∈ M.traceDoubles, W ∈ q.pendantSet H T J V
  · obtain ⟨V,hv,wv⟩ := host
    have absent : V ∉ A.contributors W := fun h =>
      (mem_sdiff.mp hv).2 (mem_sdiff.mp (mem_filter.mp h).1).1
    have lim := A.foreign_limit wi wv
    rw [erase_eq_of_notMem absent] at lim
    have many : ((A.contributors W).card:ℝ) ≤ 2 := by exact_mod_cast lim
    have rate (U) (hu : U ∈ A.contributors W) : A.fee U W ≤ 0.8*solo z := by
      have diff : V ≠ U := fun eq => absent (eq ▸ hu)
      exact (A.fee_upper wi hu nn top).2 (disjoint_left.mp (q.pendantSet_disjoint diff) wv)
    have bill := sum_le_sum rate
    rw [sum_const,nsmul_eq_mul] at bill
    have single : (∑ U ∈ A.contributors W, A.fee U W) ≤ 1.6*solo z := by
      linarith only [bill,mul_le_mul_of_nonneg_right many (solo_nn nn)]
    have eq := M.paired_demand hv wv
    change M.receipts W + (∑ U ∈ M.traceDoubles, M.doubleFee U W) = _ at eq
    rw [add_left_cancel eq]
    exact (add_le_add single le_rfl).trans
      (mixed_double _ _ _)
  push Not at host
  rw [sum_eq_zero (f:=fun V => M.doubleFee V W) (fun V hv => ite_eq_right (host V hv)),add_zero]
  have lim : ((A.contributors W).card:ℝ) ≤ 3 := by exact_mod_cast A.contributor_limit wi
  have bill := sum_le_sum (s:=A.contributors W) fun _ hu => (A.fee_upper wi hu nn top).1
  rw [sum_const,nsmul_eq_mul] at bill
  have bound : solo z ≤ (Paths.Price.eps:ℝ) := min_le_left _ _
  linarith only [bill,mul_le_mul_of_nonneg_right lim (solo_nn nn),bound,
    MissBatch.mark_coefficients.2.2.2.1]


variable {B : q.BlockTrees} {N : q.BranchBatch (B.heavy J) T J} (C : N.TracePlan)

theorem sparse_forest (hx : x ∈ subtourLP n) (hq : q.Full)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card) :
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J ≤
    B.completionCap J + q.directBudget J +
      0.219*((q.spare (B.heavy J) J:ℝ)+(q.heavyClasses (B.heavy J) J).card - 1) +
      0.146*((q.marked J).card:ℝ) := by
  have hj := N.path.rel
  choose p hp top using fun W => exists_max_image (J ∩ q.ordinary)
    (fun U => q.bond q.F U W) hj.2.1
  have basis := N.path.base
  have paid := mixed_stars hx hq hj basis (B.best _ (mem_filter.mp hj.1).1) hm p hp
    (show q.isolates J ⊆ q.isolates J from Subset.rfl)
    (empty_setting basis) (fun _ h _ => by
      rw [union_empty]
      exact q.isolate_no_heavy hj.1 basis h)
  rw [sum_empty,add_zero] at paid
  have stars : (∑ W ∈ q.isolates J, C.combined W) ≤
      ∑ W ∈ q.isolates J, mixedDebt (q.bond q.F (p W) W) :=
    sum_le_sum fun W hw => le_min (C.combined_cap hw (q.bond_nn hx ..) (top W))
      (C.combined_peak hw (q.bond_nn hx ..) (top W))
  have marks := (le_add_of_nonneg_right (sum_nonneg (s:=q.isolates J ∩ q.marked J)
    (fun W _ => leafTicket_nn (q.bond_nn hx q.F (p W) W)))).trans (height_tickets hx hq hj p hp)
  unfold BlockTrees.completionCap
  linarith only [stars,marks,paid]

end BranchBatch.TracePlan

namespace PriceRun
open Step Residual Route Paths.Search
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem sparse_flip_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card) :
    P.localGap A G J + 0.379*(q.spare (B.heavy J) J:ℝ) ≤
      0.0192 + 0.139*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.146*((q.marked J).card:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  obtain ⟨C⟩ := N.has_trace
  have pool : (∑ V ∈ J \ q.isolates J, unitVa x V) ≤ q.bridgeCreditAt J := by
    rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨hj,zero⟩)]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ hv _ =>
      q.unitVa_nn_at hx (q.blocks.sub _ hb hv)
  linarith only [pool,P.trace_ledger A G N hx hq hs hsat,C.mixed_rates zero hx hq,
    C.sparse_forest hx hq hm]

theorem single_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) (zero : q.cycles J = 0)
    (one : (q.heavyClasses (B.heavy J) J).card = 1) :
    q.spare (B.heavy J) J = 1 := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have h := (q.cutDeficit_nn (mem_filter.mp hj).1).trans_lt price
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have multi := P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h
  have act : 0 < P.offPathUnits A G J := by
    by_contra! empty
    have old := P.offPath_limit A G hx hq hs hf hsat hp J
    rw [Nat.eq_zero_of_le_zero empty,Nat.cast_zero,mul_zero,mul_zero] at old
    exact pos.not_ge old
  have ne := (P.offPath_support A G act).2.1
  have basis := B.basis J (mem_filter.mp hj).1
  have room := q.classes_bound hr.1 basis (q.relevant_two hr)
  by_contra wrong
  have two : (2:ℝ) ≤ (q.spare (B.heavy J) J:ℝ) := by
    exact_mod_cast (show 2 ≤ q.spare (B.heavy J) J by unfold spare at wrong ⊢; omega)
  have count := card_sdiff_add_card_inter (q.marked J) (q.isolates J)
  rw [inter_comm] at count
  have non := card_le_card (show q.marked J \ q.isolates J ⊆ q.terminals J \ q.isolates J from
    sdiff_subset_sdiff (q.mark_terminal_base J) Subset.rfl)
  rw [card_sdiff_of_subset (show q.isolates J ⊆ q.terminals J from filter_subset _ _)] at non
  have lim : (((q.marked J \ q.isolates J).card):ℝ) ≤ (q.spare (B.heavy J) J:ℝ) + 2 :=
    by exact_mod_cast (show ((q.marked J \ q.isolates J).card:ℤ) ≤ q.spare (B.heavy J) J + 2 by
      unfold spare; omega)
  have iso : (q.isolates J ∩ q.marked J).card ≤ 1 := by
    by_contra! large
    have yes : (2:ℝ) ≤ (((q.isolates J ∩ q.marked J).card):ℝ) :=
      by exact_mod_cast (show 2 ≤ (q.isolates J ∩ q.marked J).card by omega)
    have bound := P.flip_limit A G hx hq hs hsat hr zero
    rw [flipLimit,one,Nat.cast_one] at bound
    linarith only [two,yes,lim,bound,h]
  rcases le_or_gt ((q.marked J).card + 2) (q.terminals J).card with sparse|dense
  · have bill := P.sparse_flip_limit A G hx hq hs hsat hr zero sparse
    rw [one,Nat.cast_one] at bill
    have many : ((q.marked J).card:ℝ) ≤ (q.spare (B.heavy J) J:ℝ) + 3 :=
      by exact_mod_cast (show ((q.marked J).card:ℤ) ≤ q.spare (B.heavy J) J + 3 by
        unfold spare; omega)
    linarith only [two,bill,h,many]
  have p : (q.isolates J).card = 2 := by omega
  have diff : (q.terminals J).card - (q.marked J).card = 1 := by omega
  have special : specialFee (q.terminals J).card (q.marked J).card (q.isolates J).card = 0 := by
    rw [specialFee,ite_eq_right (by omega)]
  have fee := fee_special (q.classes_positive hr.2.1 (B.heavy J)) multi
    (show (q.isolates J).card + 2*(q.heavyClasses (B.heavy J) J).card ≤ (q.terminals J).card
      by omega) (card_le_card (q.mark_terminal_base J))
  rw [special,Nat.cast_zero] at fee
  have hb := (mem_filter.mp hj).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hr,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  have card : (N.claimants.card:ℝ) ≤ ((q.isolates J).card:ℝ) := by exact_mod_cast N.claim_count
  have first := P.branch_net A G N hx hq hs hsat
  have second := N.ticket_rates hx hq
  have third := N.dense_tickets hx hq
  rw [zero,Nat.cast_zero] at second
  rw [diff,Nat.cast_one] at third
  have pn : ((q.isolates J).card:ℝ) = 2 := by exact_mod_cast p
  have kn : ((q.heavyClasses (B.heavy J) J).card:ℝ) = 1 := by exact_mod_cast one
  unfold spare at first second two
  push_cast at first second two
  linarith only [h,two,first,second,third,card,fee,pn,kn,mul_nonneg qe_nonneg (q.hard_nn hx J),
    q.bridgeCreditAt_nn hx hj,mul_nonneg tariff_values.2.1 (N.free_nn hx)]

end PriceRun
end Reservations.Bands.Region.Schedule


namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def SinglePriceComparison : Prop :=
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
        (L.localPlan R).cycles J = 0 →
        ((L.localPlan R).heavyClasses ((P.bases R).heavy J) J).card = 1 →
        (L.localPlan R).spare ((P.bases R).heavy J) J = 1) →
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



theorem pathEstimates_of_single_price (price : SinglePriceComparison) : PathEstimates := by
  apply pathEstimates_of_mixed_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    flip attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  refine price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    ?_ flip attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  intro R J pos
  exact (P.search R).single_limit (a.dirs R) (a.pairs.earlier R) hx (full R)
    (ordinary L R) (a.funded R) (hb.saturated R) (hb.parallel R) pos

end Manuscript
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.single_limit
#print axioms Reservations.Manuscript.pathEstimates_of_single_price
