import Reservations.CloudEndBonusTurns
import Reservations.CloudCycleRates

/-! # A trace into a marked terminal needs no far-end allowance
The other two usable neighbours lie outside the ordinary segment.
Their mass and the positive mark leave less than one unit on it. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
variable {I : Finset (Piece n)} {Z X : Piece n}

namespace BranchForest
variable (b : q.BranchForest H T J)
include b

theorem off_marked_tip_mass (off : Z ∉ q.vertices (q.circuit J).pool J) (hx : x ∈ subtourLP n) (hq : q.Full)
    (good : ¬q.barrier H T J Z) (hz : Z ∈ q.marked J)
    (hi : I ⊆ J ∩ q.ordinary) (hit : ∃ W ∈ I, (core R.graph J).Adj W Z) :
    (∑ W ∈ I, q.bond q.F Z W) ≤ 1 := by
  obtain ⟨W,hw,wz⟩ := hit
  have hj := b.rel.1
  have sub := q.blocks.sub _ (mem_filter.mp hj).1
  have ht := q.mark_terminal_base J hz
  obtain ⟨zj,zo,zl,h3,mark⟩ := mem_filter.mp hz
  have he := (mem_filter.mp (mem_sdiff.mp zo).1).2.2.2.2.1
  have wm : W ∈ usable R.graph J Z := mem_usable.mpr ⟨(mem_inter.mp (hi hw)).1,wz.symm⟩
  let K := (usable R.graph J Z).erase W
  have card : K.card = 2 := by unfold K; rw [card_erase_of_mem wm,h3]
  have apart : Disjoint I K := by
    refine disjoint_left.mpr fun V hv vk => ?_
    obtain ⟨ne,vh⟩ := mem_erase.mp vk
    have zv : (core R.graph J).Adj Z V := (mem_usable.mp vh).2
    exact ne ((q.circuit J).off_unique b off good ht (hi hv) (hi hw) zv.symm wz)
  have high : (∑ V ∈ K, (1-Incidence.paperPolicy.f-q.loss Z-surcharge x V)) ≤
      ∑ V ∈ K, pairSum x Z V :=
    sum_le_sum fun _ v => (q.heavy hx hq sub (mem_filter.mp hj).2 zj
      (q.only_neighbors hj zj zo) he zl (mem_erase.mp v).2).1.le
  rw [sum_sub_distrib,sum_const,card,nsmul_eq_mul,Nat.cast_ofNat] at high
  have cap := sum_le_sum (s:=K) fun V _ => surcharge_le (x:=x) V
  rw [sum_const,card,nsmul_eq_mul,Nat.cast_ofNat] at cap
  have positive := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) Schedule.theta_pos) mark
  rw [q.mark_eq,delta,← add_sum_erase _ (surcharge x) wm] at positive
  unfold Schedule.D₀ at positive
  have inside : (∑ V ∈ I, q.bond q.F Z V) ≤
      ∑ V ∈ q.neighbors Z \ K, pairSum x Z V := by
    let A := I.filter ((q.indexed q.F).Adj Z)
    have subset : A ⊆ q.neighbors Z \ K := by
      intro V hv
      obtain ⟨vi,adj⟩ := mem_filter.mp hv
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub (mem_inter.mp (hi vi)).1,
        q.indexed_le Subset.rfl adj⟩,disjoint_left.mp apart vi⟩
    unfold bond
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg subset fun _ _ _ => pairSum_nonneg hx.1 _ _
  rw [sum_sdiff_eq_sub (erase_subset W _ |>.trans (q.usable_neighbors sub Z))] at inside
  have eq : q.loss Z = cutSum x Z - ∑ V ∈ q.neighbors Z, pairSum x Z V := rfl
  have constants : Incidence.paperPolicy.θ + Incidence.paperPolicy.y/2 +
      Incidence.paperPolicy.f + Incidence.paperPolicy.fH ≤ 1 := by
    norm_num [Incidence.paperPolicy,Column.theta,Column.y,Column.f,Column.fH]
  dsimp only [K] at high cap
  linarith only [constants,eq,inside,he,high,cap,positive,surcharge_nn (x:=x) W]

end BranchForest

theorem TraceDirection.off_marked_debit (a : q.TraceDirection H T J U X)
    (s : q.TwinSegment J U X Z I) (off : Z ∉ q.vertices (q.circuit J).pool J)
    (hx : x ∈ subtourLP n) (hq : q.Full)
    (good : ¬q.barrier H T J Z) (hz : Z ∈ q.marked J) :
    q.tipDebit (insert U I) Z = 0 := by
  have sub := insert_subset a.owner s.inside
  have mass := a.b.off_marked_tip_mass off hx hq good hz sub (a.tip_hit s)
  have fin := q.blocks.sub _ (mem_filter.mp a.b.rel.1).1
  have exp := q.exposure_two hx (sub.trans (inter_subset_left.trans fin))
    (insert_nonempty _ _) (fun h => (mem_sdiff.mp (q.mark_terminal_base J hz)).2
      (mem_inter.mp (sub (h (fin (mem_filter.mp hz).1)))).2)
  have cost : q.tipCharge (insert U I) Z ≤ 0 := by unfold tipCharge; linarith only [mass,exp]
  rw [tipDebit,max_eq_left cost,mul_zero,min_eq_right MissBatch.betaFacts.1]

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)

theorem off_marked_far (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.traceSingles, A.cost U) +
      0.1*(∑ W ∈ (q.marked J \ q.isolates J) ∩ q.tracePool J, (cutSum x W - 2)) ≤
    ∑ V ∈ q.tracePool J, unitVa x V := by
  have sub (U) (hu : U ∈ M.traceSingles) : A.far U ∈ q.tracePool J :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨A.far_mem hu,A.off_forward (q.circuit J) hu⟩,(A.segment U hu).apart⟩
  have eq : (q.tracePool J).filter (fun W => W ∈ q.marked J) = (q.marked J \ q.isolates J) ∩ q.tracePool J := by
    ext W
    simp only [mem_filter,mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨⟨h.2,(mem_sdiff.mp h.1).2⟩,h.1⟩,fun h => ⟨h.2,h.1.1⟩⟩
  rw [← sum_fiberwise_of_maps_to (g:=A.far) sub A.cost,←eq,sum_filter,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun W hw => ?_
  split
  next marked =>
    have vanish (U) (hu : U ∈ M.traceSingles.filter fun U => A.far U = W) : A.cost U = 0 := by
      obtain ⟨us,eq'⟩ := mem_filter.mp hu
      exact (A.arrow us).off_marked_debit (A.segment U us)
        (A.off_forward (q.circuit J) us) hx hq (A.clear U us) (eq'.symm ▸ marked)
    rw [sum_eq_zero vanish,zero_add]
    have he := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp marked).2.1).1).2.2.2.2.1
    have nn := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1
      (mem_sdiff.mp (mem_sdiff.mp hw).1).1))
    unfold unitVa
    change cutSum x W - 2 ≤ (Column.y:ℝ) at he
    apply le_min <;> norm_num [Paths.Price.eps,Column.f,Column.y] at he ⊢ <;> linarith only [he,nn]
  rw [mul_zero,add_zero]
  exact A.off_far_cap hx (mem_sdiff.mp (mem_sdiff.mp hw).1).1

theorem off_high_end_bonus (hx : x ∈ subtourLP n) (hq : q.Full)
    (many : 3 ≤ (q.twoTerminals J).card) :
    0.065*(∑ W ∈ (q.marked J \ q.isolates J) ∩ q.tracePool J, q.height J W) ≤
      A.offReserve + A.unusedTurns + (∑ W ∈ q.isolates J, A.rescuedFee W) := by
  let E := (q.marked J \ q.isolates J) ∩ q.tracePool J
  let F := (J ∩ q.ordinary) \ (q.circuit J).interior
  have complete (W) (hw : W ∈ E) (U) (hu : U ∈ usable R.graph J W)
      (ho : U ∈ q.ordinary) : U ∈ F := by
    have off := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hw).2).1).2
    have wj := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hw).2).1).1
    have near := q.usable_neighbors (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1) U
      (usable_symm wj hu)
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_usable.mp hu).1,ho⟩,fun h =>
      off ((q.circuit J).neighbor_in_support M.path.rel.1 h near)⟩
  have hr (W) (hw : W ∈ A.reversals) : A.peer W ∈ F :=
    mem_sdiff.mpr ⟨(A.reverse hw).owner,fun h => A.off_peer _ hw (mem_inter.mp h).1⟩
  have price := A.shared_account (E:=E) (F:=F) hx hq many inter_subset_left sdiff_subset complete hr
  have turns := A.end_turns (E:=E) hx hq inter_subset_left
  unfold F at price
  rw [sum_sdiff_eq_sub (q.circuit J).in_subset] at price
  rw [offReserve,q.hard_eq M.path.rel,blockLosses,CycleSet.insideLoss]
  unfold E at price turns
  linarith only [price,turns,A.off_marked_far hx hq]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.off_high_end_bonus
