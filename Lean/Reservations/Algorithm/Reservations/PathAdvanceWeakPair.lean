import Reservations.PathAdvanceWeakStar

/-!
# Pairing weak isolates with a substantial terminal bond

When both ends still need attachments, one terminal bond above .108
pays both .049 charges. A forest may leave one endpoint without a
separate attachment because its final completion is chosen afterward.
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

def richSplits (q : Schedule R R.children) (J : Finset (Piece n)) :=
  (q.weakSplits J).filter fun W => W ∉ q.marked J ∧
    ∃ V ∈ q.terminals J, V ∉ q.marked J ∧ 0.108 < q.bond q.F W V

def poorSplits (q : Schedule R R.children) (J : Finset (Piece n)) :=
  q.weakSplits J \ q.richSplits J

def improvedReceipt (q : Schedule R R.children) (J : Finset (Piece n))
    (p : Piece n → Piece n) (W : Piece n) :=
  if W ∈ q.richSplits J then 0.049 else min 1 (q.bond q.F (p W) W)

def improvedCharge (q : Schedule R R.children) (J : Finset (Piece n))
    (p : Piece n → Piece n) (W : Piece n) :=
  q.improvedReceipt J p W + q.turnMark J W + (if W ∈ q.marked J then 0.200 else 0)

theorem splitReceipt_le (hx : x ∈ subtourLP n) (p : Piece n → Piece n) (W) :
    q.splitReceipt J p W ≤ q.improvedReceipt J p W + if W ∈ q.poorSplits J then 0.049 else 0 := by
  rw [splitReceipt,improvedReceipt]
  by_cases rich : W ∈ q.richSplits J
  · rw [ite_eq_left rich,ite_eq_left (mem_filter.mp rich).1]
    exact le_add_of_nonneg_right (ite_nonneg (by norm_num) le_rfl)
  rw [ite_eq_right rich]
  split
  next weak =>
    rw [ite_eq_left (show W ∈ q.poorSplits J from mem_sdiff.mpr ⟨weak,rich⟩)]
    exact le_add_of_nonneg_left (le_min zero_le_one (q.bond_nn hx ..))
  exact le_add_of_nonneg_right (ite_nonneg (by norm_num) le_rfl)

theorem improved_plain (p : Piece n → Piece n) (hw : W ∉ q.richSplits J) :
    q.improvedCharge J p W = q.branchCharge J p W := by
  rw [improvedCharge,improvedReceipt,ite_eq_right hw,branchCharge]

theorem improved_rich (p : Piece n → Piece n) (hw : W ∈ q.richSplits J) :
    q.improvedCharge J p W = 0.049 := by
  have no := (mem_filter.mp hw).2.1
  rw [improvedCharge,improvedReceipt,ite_eq_left hw,turnMark,ite_eq_right no,
    ite_eq_right no,add_zero,add_zero]

namespace TurnForest
variable {B : q.BlockTrees} (hj : q.relevant J)
  (p : Piece n → Piece n) (hp : ∀ W, p W ∈ J ∩ q.ordinary)
include hj hp

theorem attach_improved (hx : x ∈ subtourLP n) (hq : q.Full) (F : TurnForest B J I H) :
    B.turnCap J H + (∑ W ∈ I, q.improvedCharge J p W) ≤ B.completionCap J := by
  induction I using Finset.strongInductionOn generalizing H with
  | _ I ih =>
    by_cases all : I ⊆ q.marked J
    · have eq : ∀ W ∈ I, q.improvedCharge J p W = q.branchCharge J p W :=
        fun W hw => improved_plain p (fun h => (mem_filter.mp h).2.1 (all hw))
      rw [sum_congr rfl eq]
      exact attach_all hj p hp hx hq F
    by_cases plain : ∃ W ∈ I, W ∉ q.marked J ∧ W ∉ q.richSplits J
    · obtain ⟨W,hw,wm,no⟩ := plain
      obtain ⟨D,f,step⟩ := ordinary_extension hj p hp F hw wm
      rw [← add_sum_erase _ _ hw,← add_assoc,improved_plain p no]
      exact (add_le_add step le_rfl).trans (ih _ (erase_ssubset hw) f)
    push Not at plain
    obtain ⟨W,hw,wm⟩ := not_subset.mp all
    have rich := plain W hw wm
    obtain ⟨_,_,V,hv,vm,high⟩ := mem_filter.mp rich
    have edge : R.graph.Adj W V := by
      rw [bond] at high
      split at high
      next h => exact q.indexed_le Subset.rfl h
      norm_num at high
    have val : 0.098 ≤ min 1 (pairSum x V W) := by
      rw [pairSum_comm]
      exact le_min (by norm_num) (le_trans (by norm_num : (0.098:ℝ) ≤ 0.108)
        (high.le.trans (q.bond_le hx q.F W V)))
    rw [← add_sum_erase _ _ hw,improved_rich p rich]
    have vj := (mem_sdiff.mp hv).1
    by_cases inside : V ∈ I
    · have vi := mem_erase.mpr ⟨edge.ne.symm,inside⟩
      obtain ⟨D,f,step⟩ := (F.drop W).extend (mem_sdiff.mp (mem_filter.mp (F.pool hw)).1).1
        (notMem_erase _ _) vi edge
      have strict : (I.erase W).erase V ⊂ I :=
        (erase_ssubset vi).trans (erase_ssubset hw)
      rw [← add_sum_erase (I.erase W) _ vi,improved_rich p (plain V inside vm)]
      rw [pairSum_comm] at step
      linarith only [val,step,ih _ strict f]
    obtain ⟨D,f,step⟩ := F.extend vj inside hw edge.symm
    linarith only [val,step,ih _ (erase_ssubset hw) f]

end TurnForest
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TurnForest.attach_improved
