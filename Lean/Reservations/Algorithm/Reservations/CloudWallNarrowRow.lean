import Reservations.CloudWallSchedule
import Reservations.CloudWallTrigger
import Reservations.CloudWallSparseQuote
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Lower segment of the two-pole regional comparison. -/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open HeadPole (unused headCoeff)
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 5400

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (P : d.Region)
  {U V : Piece (n+1)} {z : ℝ}

open Exterior.Proposals Exterior.Trees.Count
local notation "S" => Bands.rootFree P.P
local notation "E" => Grid.excess x P.P
local notation "M" => bestSplit L

variable (ν : TreeDist n (internal x))

theorem ordinary_row (mixed : Exterior.MixedChart.Endpoints) (hν : IsMaxEntropyLimit ν)
    (h : eligibleRegion P) (hs : P.P ∉ L.removals)
    (lo : (Column.y:ℝ) < E) (high : E < 0.4) :
    L.regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν P.P
      (L.mixedAward M P + regionalAdd L P 0/(Column.extCost:ℝ)) := by
  obtain ⟨he,hP,hE,lt⟩ := scheduled_P P h
  have el := L.scheduled_eligible P h
  have hp := tree_probability_pos hx ν _ hP lt
  apply regional_row L P mixed ν hν h hs lo high hp
  have price := Stage.mixed_payment L.regionList hx ν hν el hP hp (hE.symm.trans_le high.le)
  have ha : Stage.added L.regionList S = L.mixedTargets P := L.scheduled_sum P h _
  dsimp only at price
  have small : 0.24 < E := (by norm_num [Column.y] : (0.24:ℝ) < Column.y).trans lo
  rw [ha,L.scheduled_toll P h,← hE,mixedExtra,ite_eq_right small.not_ge,ite_eq_right lo.not_ge] at price
  rwa [add_zero]

theorem narrow_row (mixed : Exterior.MixedChart.Endpoints) (hν : IsMaxEntropyLimit ν)
    (h : eligibleRegion P) (hs : P.P ∉ L.removals)
    (lo : (Column.y:ℝ) < E) (high : E ≤ 0.312)
    (hu : U ∈ P.children) (hv : V ∈ P.children) (ne : U ≠ V)
    (hz : unused (P.outer U) + unused (P.outer V) ≤ z) (hi : z ≤ 0.295) :
    ∃ a : Prop, (a → 0.335 < E + z) ∧
    L.regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν P.P
      (L.mixedAward M P + regionalAdd L P
        (narrowGain E z (outerLoss ν P.P (remainingShore P U V)) a + L.mixedTargets P) /
        (Column.extCost:ℝ)) := by
  let W := remainingShore P U V
  let off := Stage.apart U V
  have sub : W ⊆ P.P := sdiff_subset
  obtain ⟨nn,cap⟩ := remaining_loss (hx:=hx) P ν hν h sub
  obtain ⟨he,hP,hE,lt⟩ := scheduled_P P h
  have el := L.scheduled_eligible P h
  have hp := tree_probability_pos hx ν _ hP lt
  have child (i) (hi : i ∈ Stage.listAt L.regionList S) :
      Stage.castShore i ∈ P.children := by
    have hi' := (Stage.from_list L.regionList el.1 hi).1
    rw [he] at hi'
    change Stage.castShore i ∈ L.tested P.P at hi'
    rw [L.tested_eq P h.1] at hi'
    exact L.candidate_child P hi'
  have cover (i) (hi : i ∈ Stage.listAt L.regionList S) (ho : off i) :
      Stage.castShore i ⊆ W := by
    have ci := child i hi
    intro j hj
    refine mem_sdiff.mpr ⟨(P.mem_children.mp ci).2 hj,?_⟩
    intro hb
    rcases mem_union.mp hb with h|h
    · exact disjoint_left.mp (P.children_disjoint ci hu ho.1) hj h
    exact disjoint_left.mp (P.children_disjoint ci hv ho.2) hj h
  have big (i) (_hi : i ∈ Stage.listAt L.regionList S) (ho : ¬off i) :
      0.70 ≤ Stage.share S x i := by
    obtain ⟨a,b⟩ := low_pole_sizes P hz hi
    rw [Stage.share_eq,he]
    change 0.70 ≤ P.outer (Stage.castShore i)
    have eq : Stage.castShore i = U ∨ Stage.castShore i = V :=
      or_iff_not_imp_left.mpr fun hU => by_contra fun hV => ho ⟨hU,hV⟩
    rcases eq with eq|eq
    · exact eq.symm ▸ a
    exact eq.symm ▸ b
  have lifted : W ⊆ Stage.castShore S := by rw [he];exact sub
  have loss := Stage.losses_subset L.regionList hx ν hν el hP hp off lifted cover
  rw [he] at loss
  have demand := two_pole_demand L P h hu hv ne hz

  have mass : ∑ i ∈ (Stage.listAt L.regionList S).filter off, Stage.share S x i ≤ E+z := by
    let F := (Stage.listAt L.regionList S).filter off
    have inside : F.image Stage.castShore ⊆ P.children \ {U,V} := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hj,offj⟩ := mem_filter.mp hj
      exact mem_sdiff.mpr ⟨child j hj,by simp [offj.1,offj.2]⟩
    have sum := (sum_le_sum_of_subset_of_nonneg inside (f:=P.outer)
      (fun k _ _ => P.outer_nn hx k)).trans (off_mass P h hu hv ne hz)
    rw [sum_image Stage.cast_inj.injOn] at sum
    refine le_trans (le_of_eq (sum_congr rfl ?_)) sum
    intro i _
    rw [Stage.share_eq,he];rfl
  have p0 (i) (hi : i ∈ Stage.listAt L.regionList S) (eq : Stage.castShore i = U) :
      1-Stage.share S x i ≤ unused (P.outer U) := by
    rw [Stage.share_eq,he,eq]
    exact le_max_right _ _
  have q0 (i) (hi : i ∈ Stage.listAt L.regionList S) (eq : Stage.castShore i = V) :
      1-Stage.share S x i ≤ unused (P.outer V) := by
    rw [Stage.share_eq,he,eq]
    exact le_max_right _ _
  have hz0 : 0 ≤ z := (add_nonneg (le_max_left _ _) (le_max_left _ _)).trans hz
  have top : E < 0.4 := by linarith only [high]
  have low := lo
  rw [hE] at demand cap low high mass
  have quote := Stage.sparse_quote L.regionList hx ν hν el hP hp low high hz0 hi demand U V hz
    p0 q0 big mass nn cap loss
  dsimp only at quote
  rw [L.scheduled_toll P h,← hE] at quote
  refine ⟨_,quote.1,?_⟩
  apply regional_row L P mixed ν hν h hs lo top hp
  linarith only [quote.2]

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.narrow_row
