import Reservations.PathAdvanceTurnAttach

/-!
# Direct forest margin after paying capped ordinary stars

On a marked isolate, one usable edge pays the bond from any ordinary
center, the mark itself, and .200 of additional margin. Unmarked
isolates can be attached to arbitrary ordinary centers first.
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

def branchCharge (q : Schedule R R.children) (J : Finset (Piece n))
    (p : Piece n → Piece n) (W : Piece n) :=
  min 1 (q.bond q.F (p W) W) + q.turnMark J W + (if W ∈ q.marked J then 0.200 else 0)

namespace TurnForest
variable {B : q.BlockTrees} (hj : q.relevant J)
  (p : Piece n → Piece n) (hp : ∀ W, p W ∈ J ∩ q.ordinary)
include hj hp

theorem marked_credit (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ q.marked J) (wi : W ∈ q.isolates J) (hv : V ∈ usable R.graph J W) :
    q.branchCharge J p W ≤ min 1 (pairSum x W V) := by
  have hz := (q.mark_delta hx hq hj.1 hw).le
  have fee := (min_le_right 1 _).trans (marked_ordinary_bond hx hq hj.1 hw wi (hp W))
  have eq : 1.25*q.height J W = (Column.R:ℝ)*q.markValue J W +
      (Paths.Price.ν:ℝ)*q.delta W (usable R.graph J W) := by
    rw [height,markValue,ite_eq_left hw,ite_eq_left (show q.active J ∧ q.isolate J W from
      ⟨hj.2.1,(mem_filter.mp wi).2⟩),
      mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  rw [branchCharge,turnMark,ite_eq_left hw,ite_eq_left hw]
  linarith only [fee,eq,turnMark_base hx hq hj.1 hw,hz,
    mul_le_mul_of_nonneg_right turnMark_limits.2.2.1 hz,
    (turnMark_credit hx hq hj.1 hw hv).1]

theorem ordinary_extension (F : TurnForest B J I H) (hw : W ∈ I) (wm : W ∉ q.marked J) :
    ∃ D, TurnForest B J (I.erase W) D ∧ B.turnCap J H + q.branchCharge J p W ≤ B.turnCap J D := by
  obtain ⟨uj,uo⟩ := mem_inter.mp (hp W)
  have no : p W ∉ I := fun h => (mem_sdiff.mp (mem_filter.mp (F.pool h)).1).2 uo
  rw [branchCharge,turnMark,ite_eq_right wm,ite_eq_right wm,add_zero,add_zero,bond]
  split
  next edge => exact F.extend uj no hw (q.indexed_le Subset.rfl edge)
  rw [min_eq_right zero_le_one,add_zero]
  exact ⟨H,F.drop W,le_rfl⟩

theorem branch_extension (hx : x ∈ subtourLP n) (hq : q.Full)
    (F : TurnForest B J I H) (nonempty : I.Nonempty) :
    ∃ W ∈ I, ∃ D, TurnForest B J (I.erase W) D ∧
      B.turnCap J H + q.branchCharge J p W ≤ B.turnCap J D := by
  by_cases all : I ⊆ q.marked J
  · obtain ⟨X,hx'⟩ := hj.2.1
    have sub : I ⊂ J :=
      ⟨F.pool.trans ((filter_subset _ _).trans (q.terminal_sub J)),fun h =>
        (mem_sdiff.mp (mem_filter.mp (F.pool (h (mem_inter.mp hx').1))).1).2
          (mem_inter.mp hx').2⟩
    obtain ⟨W,hw,V,hv,edge,no⟩ := cross_of_connected
      (mem_filter.mp hj.1).2.core_biconnected.connected sub nonempty
    have pay := marked_credit hj p hp hx hq (all hw) (F.pool hw) (mem_usable.mpr ⟨hv,edge⟩)
    rw [pairSum_comm] at pay
    obtain ⟨D,f,step⟩ := F.extend hv no hw edge.1.symm
    exact ⟨W,hw,D,f,(add_le_add le_rfl pay).trans step⟩
  obtain ⟨W,hw,wm⟩ := not_subset.mp all
  exact ⟨W,hw,ordinary_extension hj p hp F hw wm⟩

theorem attach_all (hx : x ∈ subtourLP n) (hq : q.Full) (F : TurnForest B J I H) :
    B.turnCap J H + (∑ W ∈ I, q.branchCharge J p W) ≤ B.completionCap J := by
  induction I using Finset.strongInductionOn generalizing H with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|yes
    · rw [sum_empty,add_zero]
      exact F.finish hx
    obtain ⟨W,hw,D,f,step⟩ := branch_extension hj p hp hx hq F yes
    rw [← add_sum_erase _ _ hw,← add_assoc]
    exact (add_le_add step le_rfl).trans (ih _ (erase_ssubset hw) f)


end TurnForest
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TurnForest.attach_all
