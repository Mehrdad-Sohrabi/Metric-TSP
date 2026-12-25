import Reservations.PathAdvanceMixedTwins
import Reservations.PathMarkParity

/-!
# Fewer spare terminals than heavy components in an acyclic shortfall

Sparse blocks use the two mixed ranks. Dense blocks use the full
direct rank with the ticket bound and the parity of a marked core.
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
variable {B : q.BlockTrees} {N : q.BranchBatch (B.heavy J) T J} (C : N.TracePlan)

theorem two_rank_forest (hx : x ∈ subtourLP n) (hq : q.Full)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card) :
    (∑ W ∈ q.isolates J, C.combined W) + q.allMarks J ≤
    B.completionCap J + q.directBudget J + q.mixedMargin (B.heavy J) J := by
  have hj := N.path.rel
  choose p hp top using fun W => exists_max_image (J ∩ q.ordinary)
    (fun U => q.bond q.F U W) hj.2.1
  have basis := N.path.base
  have paid := two_rank_stars hx hq hj basis (B.best _ (mem_filter.mp hj.1).1) hm p hp
    (show q.isolates J \ q.marked J ⊆ q.isolates J \ q.marked J from Subset.rfl)
    (empty_setting basis) (by
      rintro _ _ ⟨i,j,_,_,adj⟩
      exact (notMem_empty _ (edgeGraph_adj.mp adj).1).elim)
    (fun _ h _ => by
      rw [union_empty]
      exact q.isolate_no_heavy hj.1 basis (mem_sdiff.mp h).1)
  rw [sum_empty,add_zero] at paid
  have stars : (∑ W ∈ q.isolates J \ q.marked J, C.combined W) ≤
      ∑ W ∈ q.isolates J \ q.marked J, mixedDebt (q.bond q.F (p W) W) :=
    sum_le_sum fun W hw => le_min
      (C.combined_cap (mem_sdiff.mp hw).1 (q.bond_nn hx ..) (top W))
      (C.combined_peak (mem_sdiff.mp hw).1 (q.bond_nn hx ..) (top W))
  rw [← sum_inter_add_sum_sdiff (q.isolates J) (q.marked J)]
  unfold BlockTrees.completionCap
  linarith only [stars,C.mixed_height hx hq,paid]

end BranchBatch.TracePlan

namespace PriceRun
open Step Residual Route Paths.Search
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem sparse_two_rank (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card)
    (ha : ((q.heavyClasses (B.heavy J) J).card:ℤ) ≤ q.spare (B.heavy J) J) :
    P.localGap A G J ≤ 0 := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  obtain ⟨C⟩ := N.has_trace
  have pool : (∑ V ∈ J \ q.isolates J, unitVa x V) ≤ q.bridgeCreditAt J := by
    rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨hj,zero⟩)]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ hv _ =>
      q.unitVa_nn_at hx (q.blocks.sub _ hb hv)
  have paid := C.two_rank_forest hx hq hm
  rw [mixedMargin,ite_eq_left ha] at paid
  linarith only [pool,P.trace_ledger A G N hx hq hs hsat,C.mixed_rates zero hx hq,paid]

theorem discount_ledger (M : q.BranchBatch (B.heavy J) (q.portion P.tree J) J) (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) :
    P.localGap A G J + qE*q.hardLoss J + B.completionCap J + ((Column.R:ℝ)-1)*((q.isolates J).card:ℝ) +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.320*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      (1+Paths.Global.T)*M.freeLoss + q.bridgeCreditAt J + q.directBudget J ≤
        (∑ U ∈ M.owners, M.rate U) + q.allMarks J + 0.117*((P.discounted J).card:ℝ) := by
  have hj := M.path.rel
  have hb := (mem_filter.mp hj.1).1
  have discount : Paths.Global.cs ≤ 0.117 := by
    norm_num [Paths.Global.cs,Paths.Price.η,Column.rho,Column.v,Column.zeta,Column.mu]
  have close : 1-2*(Column.R:ℝ) ≤ -1.320 := by
    norm_num [Column.R,Column.B,Column.f,Column.v,Column.zeta,Column.mu,Column.rho]
  have h₀ := min_le_left (P.openCost A G J) (P.countCost A J)
  conv_rhs at h₀ =>
    rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,
      q.rank_decomposition (B.heavy J) hj]
  have positive : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj.1 (B.basis J hb) (q.relevant_two hj))
  have extra : 0 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast q.classes_positive hj.2.1 (B.heavy J))
  have ht := P.branch_premium A G M hx hq
  rw [RegionalDirections.unused,TestBill.net] at ht
  have h₁ : B.prescribedLoss J + M.freeLoss ≤ P.baseBill A G J + q.hardLoss J +
      ∑ U ∈ M.owners, M.due U := by
    rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1]
    exact M.ledger (A.blocks J hj.1) G hx hq (hsat J hj.1)
  rw [baseBill] at h₁
  rw [localGap,ite_eq_left hj.2,blockNet,RegionalDirections.unused,TestBill.net]
  rw [allMarks]
  simp only [BranchBatch.rate,← mul_sum,markValue]
  linarith only [h₀,ht,mul_le_mul_of_nonneg_left h₁ tariff_values.2.1,
    B.refund_nn hb,q.pressureCredit_nn J,

    mul_nonneg qe_nonneg (q.hard_nn hx J),
    mul_le_mul_of_nonneg_right missed_rates.2.1 positive,
    mul_le_mul_of_nonneg_right close extra,
    mul_le_mul_of_nonneg_right discount (Nat.cast_nonneg (α:=ℝ) (P.discounted J).card)]

theorem sparse_discount (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card)
    (ha : q.spare (B.heavy J) J < ((q.heavyClasses (B.heavy J) J).card:ℤ))
    (h : 0 < P.localGap A G J) :
    205*q.spare (B.heavy J) J + 35*((q.heavyClasses (B.heavy J) J).card:ℤ) <
      254 + 117*((P.discounted J).card:ℤ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  obtain ⟨C⟩ := N.has_trace
  have pool : (∑ V ∈ J \ q.isolates J, unitVa x V) ≤ q.bridgeCreditAt J := by
    rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨hj,zero⟩)]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ hv _ =>
      q.unitVa_nn_at hx (q.blocks.sub _ hb hv)
  have paid := C.two_rank_forest hx hq hm
  rw [mixedMargin,ite_eq_right ha.not_ge] at paid
  have a : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast q.spare_nn hj.1 b.base (q.relevant_two hj)
  have k : (1:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) :=
    by exact_mod_cast q.classes_positive hj.2.1 (B.heavy J)
  have cost : 205*(q.spare (B.heavy J) J:ℝ) + 35*((q.heavyClasses (B.heavy J) J).card:ℝ) <
      254 + 117*((P.discounted J).card:ℝ) := by
    linarith only [a,k,h,pool,P.discount_ledger A G N hx hq hs hsat,
      C.sharp_mixed_rates zero hx hq,paid]
  exact_mod_cast cost

theorem dense_two_rank (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (multi : 2 ≤ (q.isolates J).card)
    (dense : (q.terminals J).card ≤ (q.marked J).card + 1)
    (ha : ((q.heavyClasses (B.heavy J) J).card:ℤ) ≤ q.spare (B.heavy J) J) :
    P.localGap A G J ≤ 0 := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have ht := q.classes_bound hj.1 b.base (q.relevant_two hj)
  have card : (N.claimants.card:ℝ) ≤ ((q.isolates J).card:ℝ) := by exact_mod_cast N.claim_count
  have first := P.branch_net A G N hx hq hs hsat
  have second := N.ticket_rates hx hq
  rw [zero,Nat.cast_zero] at second
  have fee := fee_special hk multi
    (show (q.isolates J).card + 2*(q.heavyClasses (B.heavy J) J).card ≤ (q.terminals J).card
      by omega) (card_le_card (q.mark_terminal_base J))
  unfold spare at first second
  push_cast at first second
  have cost : P.localGap A G J + 0.377*(q.spare (B.heavy J) J:ℝ) +
      0.217*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) ≤
      0.053*((q.isolates J).card:ℝ) +
        0.001*(specialFee (q.terminals J).card (q.marked J).card (q.isolates J).card:ℝ) +
        0.205*(((q.terminals J).card-(q.marked J).card:ℕ):ℝ) := by
    unfold spare
    push_cast
    linarith only [first,second,N.dense_tickets hx hq,card,fee,mul_nonneg qe_nonneg (q.hard_nn hx J),
      q.bridgeCreditAt_nn hx hj.1,mul_nonneg tariff_values.2.1 (N.free_nn hx)]
  have count := card_sdiff_add_card_inter (q.marked J) (q.isolates J)
  rw [inter_comm] at count
  have non := card_le_card (show q.marked J \ q.isolates J ⊆ q.terminals J \ q.isolates J from
    sdiff_subset_sdiff (q.mark_terminal_base J) Subset.rfl)
  rw [card_sdiff_of_subset (show q.isolates J ⊆ q.terminals J from filter_subset _ _)] at non
  have low : ((q.isolates J).card:ℝ) ≤ (((q.isolates J ∩ q.marked J).card):ℝ) + 1 :=
    by exact_mod_cast (show (q.isolates J).card ≤ (q.isolates J ∩ q.marked J).card + 1 by omega)
  have lim : (((q.marked J \ q.isolates J).card):ℝ) ≤
      (q.spare (B.heavy J) J:ℝ) + 2*((q.heavyClasses (B.heavy J) J).card:ℝ) :=
    by exact_mod_cast (show ((q.marked J \ q.isolates J).card:ℤ) ≤ q.spare (B.heavy J) J +
      2*((q.heavyClasses (B.heavy J) J).card:ℤ) by unfold spare; omega)
  have bound := P.flip_limit A G hx hq hs hsat hj zero
  unfold flipLimit at bound
  have classes : (1:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by exact_mod_cast hk
  by_contra! pos
  have one : q.spare (B.heavy J) J = 1 := by
    by_contra other
    have big : (2:ℝ) ≤ (q.spare (B.heavy J) J:ℝ) :=
      by exact_mod_cast (show 2 ≤ q.spare (B.heavy J) J by omega)
    have extra : (specialFee (q.terminals J).card (q.marked J).card (q.isolates J).card:ℝ) +
        205*(((q.terminals J).card-(q.marked J).card:ℕ):ℝ) ≤ 302 := by
      exact_mod_cast (show specialFee (q.terminals J).card (q.marked J).card (q.isolates J).card +
        205*((q.terminals J).card-(q.marked J).card) ≤ 302 by unfold specialFee; split <;> omega)
    linarith only [big,pos,extra,cost,low,lim,bound,classes]
  have single : (q.heavyClasses (B.heavy J) J).card = 1 := by omega
  have realone : (q.spare (B.heavy J) J:ℝ) = 1 := by exact_mod_cast one
  rw [single,Nat.cast_one] at bound lim
  have few : (q.isolates J).card ≤ 3 := by
    by_contra! many
    have yes : (4:ℝ) ≤ ((q.isolates J).card:ℝ) :=
      by exact_mod_cast (show 4 ≤ (q.isolates J).card by omega)
    linarith only [bound,lim,low,realone,pos,yes]
  have excess :
      specialFee (q.terminals J).card (q.marked J).card (q.isolates J).card +
        205*((q.terminals J).card-(q.marked J).card) ≤ 205 := by
    unfold spare at one
    unfold specialFee
    split
    next all =>
      by_cases eq : (q.isolates J).card = 2
      · have := q.odd_mark_bound (J:=J) hb (by omega)
        omega
      omega
    omega
  have extra : (specialFee (q.terminals J).card (q.marked J).card (q.isolates J).card:ℝ) +
      205*(((q.terminals J).card-(q.marked J).card:ℕ):ℝ) ≤ 205 := by exact_mod_cast excess
  have small : ((q.isolates J).card:ℝ) ≤ 3 := by exact_mod_cast few
  linarith only [pos,cost,extra,realone,small,classes]

theorem spare_lt_classes (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) (zero : q.cycles J = 0) :
    q.spare (B.heavy J) J < ((q.heavyClasses (B.heavy J) J).card:ℤ) := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have h := (q.cutDeficit_nn (mem_filter.mp hj).1).trans_lt price
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  by_contra! large
  rcases le_or_gt ((q.marked J).card + 2) (q.terminals J).card with sparse|dense
  · exact h.not_ge (P.sparse_two_rank A G hx hq hs hsat hr zero sparse large)
  exact h.not_ge (P.dense_two_rank A G hx hq hs hsat hr zero
    (P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h) (by omega) large)

theorem single_class_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (zero : q.cycles J = 0) (one : (q.heavyClasses (B.heavy J) J).card = 1) :
    P.shortfall A G J ≤ 0 := by
  by_contra! pos
  have low := P.spare_lt_classes A G hx hq hs hf hsat hp pos zero
  have high := P.single_limit A G hx hq hs hf hsat hp pos zero one
  omega

def twinRestriction (J : Finset (Piece n)) : Prop :=
  let k : ℤ := (q.heavyClasses (B.heavy J) J).card
  let a := q.spare (B.heavy J) J
  2 ≤ k ∧ a < k ∧ ((q.marked J).card + 2 ≤ (q.terminals J).card →
    205*a + 35*k < 254 + 117*((P.discounted J).card:ℤ) ∧
      ((P.discounted J).card = 0 → a = 0 ∧ k ≤ 7))

theorem twin_restriction (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) (zero : q.cycles J = 0) :
    P.twinRestriction J := by
  obtain ⟨hj,_,price,_⟩ := P.shortfall_support A G hx pos
  have h := (q.cutDeficit_nn (mem_filter.mp hj).1).trans_lt price
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have one : (q.heavyClasses (B.heavy J) J).card ≠ 1 := fun eq =>
    pos.not_ge (P.single_class_paid A G hx hq hs hf hsat hp zero eq)
  have positive := q.classes_positive hr.2.1 (B.heavy J)
  have a := q.spare_nn hr.1 (B.basis J (mem_filter.mp hj).1) (q.relevant_two hr)
  have low := P.spare_lt_classes A G hx hq hs hf hsat hp pos zero
  refine ⟨by omega,low,fun sparse => ?_⟩
  have lim := P.sparse_discount A G hx hq hs hsat hr zero sparse low h
  exact ⟨lim,fun _ => by omega⟩

end PriceRun
end Reservations.Bands.Region.Schedule


namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def TwinPriceComparison : Prop :=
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



theorem pathEstimates_of_twin_price (price : TwinPriceComparison) : PathEstimates := by
  apply pathEstimates_of_single_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    _single flip attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  refine price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    ?_ flip attachment clipped incidence route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  intro R J pos
  exact (P.search R).twin_restriction (a.dirs R) (a.pairs.earlier R) hx (full R)
    (ordinary L R) (a.funded R) (hb.saturated R) (hb.parallel R) pos

end Manuscript
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.single_class_paid
#print axioms Reservations.Manuscript.pathEstimates_of_twin_price
