import Reservations.PathAdvanceEndForest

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

theorem marked_tip_mass (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full)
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
    exact ne (b.unblocked_end zero good ht (hi hv) (hi hw) zv.symm wz)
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

theorem TraceDirection.marked_debit (a : q.TraceDirection H T J U X)
    (s : q.TwinSegment J U X Z I) (zero : q.cycles J = 0)
    (hx : x ∈ subtourLP n) (hq : q.Full)
    (good : ¬q.barrier H T J Z) (hz : Z ∈ q.marked J) :
    q.tipDebit (insert U I) Z = 0 := by
  have sub := insert_subset a.owner s.inside
  have mass := a.b.marked_tip_mass zero hx hq good hz sub (a.tip_hit s)
  have fin := q.blocks.sub _ (mem_filter.mp a.b.rel.1).1
  have exp := q.exposure_two hx (sub.trans (inter_subset_left.trans fin))
    (insert_nonempty _ _) (fun h => (mem_sdiff.mp (q.mark_terminal_base J hz)).2
      (mem_inter.mp (sub (h (fin (mem_filter.mp hz).1)))).2)
  have cost : q.tipCharge (insert U I) Z ≤ 0 := by unfold tipCharge; linarith only [mass,exp]
  rw [tipDebit,max_eq_left cost,mul_zero,min_eq_right MissBatch.betaFacts.1]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TraceDirection.marked_debit
