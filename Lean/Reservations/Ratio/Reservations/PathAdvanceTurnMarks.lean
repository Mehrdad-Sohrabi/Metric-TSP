import Reservations.PathAdvanceTurnMarkFees

/-!
# Direct-edge payments for marked isolates and poles

Every marked isolate can be added by any incident direct edge.
If it has no ordinary contacts, this attachment leaves at least
0.185 extra, so two such neighbors can pay a whole marked pole.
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
open Paths.Direct

def turnMark (q : Schedule R R.children) (J : Finset (Piece n)) (W : Piece n) :=
  if W ∈ q.marked J then
    (Column.R:ℝ)*q.markValue J W - ∑ V ∈ usable R.graph J W, markedExtra x W V
  else 0

theorem turnMark_limits :
    (Paths.Price.lp:ℝ) ≤ 0.365 ∧
    1.5 ≤ (Column.R:ℝ)/(2*Column.theta) ∧ 0.75 ≤ (Paths.Price.ν:ℝ) ∧
    0.323 ≤ (Paths.Price.cap:ℝ) ∧ 1.154 ≤ (second:ℝ) := by
  norm_num [Paths.Price.lp,Paths.Price.ν,Paths.Price.τ,Paths.Price.bp,Paths.Price.eps,
    Paths.Price.cap,Paths.Price.L,Paths.Price.Λ,second,Column.xiF,Column.ell,Column.f,
    Column.theta,Column.R,Column.B,Column.v,Column.zeta,Column.mu,Column.rho]

theorem turnMark_base (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hw : W ∈ q.marked J) :
    (Column.R:ℝ)*q.markValue J W + 1.5*q.delta W (usable R.graph J W) ≤ 0.365 := by
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right turnMark_limits.2.1
    (q.mark_delta hx hq hj hw).le)).trans ((q.mark_budget W _).trans turnMark_limits.1)

theorem turnMark_ceiling (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hw : W ∈ q.marked J) : q.turnMark J W ≤ 0.365 := by
  rw [turnMark,ite_eq_left hw]
  refine le_trans (sub_le_self _ (sum_nonneg fun _ h => q.marked_extra_nn hx hq
    (mem_sdiff.mp (q.marked_source hj hw h)).1)) ?_
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (q.mark_delta hx hq hj hw).le)).trans
    (turnMark_base hx hq hj hw)

theorem turnMark_credit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hw : W ∈ q.marked J) (hv : V ∈ usable R.graph J W) :
    let cost := min 1 (pairSum x W V) + ∑ Z ∈ usable R.graph J W, markedExtra x W Z
    (0.832*q.height J W + 0.323 ≤ cost) ∧ (1.25*q.height J W + 0.205 ≤ cost) := by
  dsimp only
  have price := q.direct_price hx hq hj hw hv
  rw [Paths.Graphic.charge] at price
  have excess := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp hj).1
    (mem_filter.mp hw).1))
  have all : markedExtra x W V ≤ ∑ Z ∈ usable R.graph J W, markedExtra x W Z :=
    single_le_sum (f:=markedExtra x W) (fun _ h => q.marked_extra_nn hx hq
      (mem_sdiff.mp (q.marked_source hj hw h)).1) hv
  have first := turnMark_limits.2.2.2.1
  have second' := mul_le_mul_of_nonneg_right turnMark_limits.2.2.2.2
    (q.height_range hx hq hj W).1
  have m₁ := le_max_left (0:ℝ) ((second:ℝ)*q.height J W - (Paths.Price.cap:ℝ))
  have m₂ := le_max_right (0:ℝ) ((second:ℝ)*q.height J W - (Paths.Price.cap:ℝ))
  constructor
  · linarith only [price,excess,all,first,m₁]
  linarith only [price,excess,all,first,second',m₁,m₂]

theorem turnMark_spare (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hw : W ∈ q.marked J) (hv : V ∈ usable R.graph J W) :
    q.turnMark J W + 0.205 ≤ min 1 (pairSum x W V) := by
  have base : (Column.R:ℝ)*q.markValue J W ≤ 1.25*q.height J W := by
    rw [height,markValue,ite_eq_left hw,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
    refine le_add_of_nonneg_right ?_
    split
    · exact mul_nonneg (by linarith only [turnMark_limits.2.2.1]) (q.mark_delta hx hq hj hw).le
    exact le_rfl
  rw [turnMark,ite_eq_left hw]
  linarith only [base,(turnMark_credit hx hq hj hw hv).2]

theorem marked_ordinary_bond (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hw : W ∈ q.marked J) (wi : W ∈ q.isolates J) (hu : U ∈ J ∩ q.ordinary) :
    q.bond q.F U W ≤ q.delta W (usable R.graph J W) := by
  by_cases edge : (q.indexed q.F).Adj U W
  · obtain ⟨wj,wo,wl,h3,_⟩ := mem_filter.mp hw
    have he := (mem_filter.mp (mem_sdiff.mp wo).1).2.2.2.2.1
    have remaining := (q.other_mass hx hq (q.blocks.sub _ (mem_filter.mp hj).1)
      (mem_filter.mp hj).2 wj (q.only_neighbors hj wj wo) he wl Subset.rfl h3).1
    have uw : U ∈ q.neighbors W \ usable R.graph J W :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨q.ordinary_final (mem_inter.mp hu).2,
        q.indexed_le Subset.rfl edge.symm⟩,
        fun h => disjoint_left.mp (mem_filter.mp wi).2 h (mem_inter.mp hu).2⟩
    rw [q.bond_rev q.F U W]
    exact (q.bond_le hx _ _ _).trans ((single_le_sum (f:=pairSum x W)
      (fun _ _ => pairSum_nonneg hx.1 _ _) uw).trans remaining.le)
  rw [bond,ite_eq_right edge]
  exact (q.mark_delta hx hq hj hw).le

namespace MissBatch.Intervals
variable {M : q.MissBatch H T J} (A : M.Intervals)

def turnNet (W : Piece n) := A.totalDue W + q.turnMark J W

theorem marked_paid (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ q.marked J) (wi : W ∈ q.isolates J) (hv : V ∈ usable R.graph J W) :
    A.turnNet W ≤ min 1 (pairSum x W V) := by
  have hj := M.path.g.rel.1
  have hz := (q.mark_delta hx hq hj hw).le
  have coarse := A.due_coarse hx wi hz (fun _ hu => marked_ordinary_bond hx hq hj hw wi hu)
  have eq : 1.25*q.height J W = (Column.R:ℝ)*q.markValue J W +
      (Paths.Price.ν:ℝ)*q.delta W (usable R.graph J W) := by
    rw [height,markValue,ite_eq_left hw,ite_eq_left (show q.active J ∧ q.isolate J W from
      ⟨M.path.g.rel.2.1,(mem_filter.mp wi).2⟩),
      mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  have nonneg : 0 ≤ (Column.R:ℝ)*q.markValue J W :=
    mul_nonneg Paths.Global.r_pos.le (mem_filter.mp hw).2.2.2.2.le
  rw [turnNet,turnMark,ite_eq_left hw]
  linarith only [coarse,eq,nonneg,turnMark_base hx hq hj hw,
    mul_le_mul_of_nonneg_right turnMark_limits.2.2.1 hz,
    (turnMark_credit hx hq hj hw hv).1,(q.height_range hx hq hj W).1]

theorem untouched_paid (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ q.marked J) (wi : W ∈ q.isolates J) (off : q.noOrdinaryTouch J W)
    (hv : V ∈ usable R.graph J W) :
    A.turnNet W + 0.185 ≤ min 1 (pairSum x W V) := by
  rw [turnNet]
  linarith only [A.due_untouched hx wi off,turnMark_spare hx hq M.path.g.rel.1 hw hv]

theorem untouched_low (hx : x ∈ subtourLP n) (wi : W ∈ q.isolates J)
    (off : q.noOrdinaryTouch J W) (un : W ∉ q.marked J) : A.turnNet W ≤ 0.0191 := by
  rw [turnNet,turnMark,ite_eq_right un,add_zero]
  exact A.due_untouched hx wi off

end MissBatch.Intervals
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.marked_paid
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.untouched_paid
