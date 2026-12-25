import Reservations.CloudWallCredit
import Reservations.CloudWallTwoPoles
import Reservations.CloudWallOuter
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The entropy row and the wall offer share a single off-pole conditional loss. -/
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

def remainingShore (U V : Piece (n+1)) := P.P \ (U ∪ V)

variable (ν : TreeDist n (internal x))

def upperGain (U V : Piece (n+1)) (z : ℝ) :=
  retainedGain E z (outerLoss ν P.P (remainingShore P U V))

include hx in
theorem remaining_loss (hν : IsMaxEntropyLimit ν) (h : eligibleRegion P)
    {W : Piece (n+1)} (hw : W ⊆ P.P) :
    0 ≤ outerLoss ν P.P W ∧ outerLoss ν P.P W ≤ E/2 := by
  let T := Bands.rootFree W
  have he : up S = P.P := Bands.lift_back h.1
  have hf : up T = W := Bands.lift_back (fun hh => h.1 (hw hh))
  have sub : T ⊆ S := by
    rw [← he,← hf] at hw
    intro i hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp (hw (mem_image_of_mem _ hi))
    exact Fin.castSucc_injective _ eq ▸ hj
  obtain ⟨_,hne,hE,hi⟩ := scheduled_P P h
  have hp := tree_probability_pos hx ν _ hne hi
  have eq := outerLoss_eq hx ν hp sub
  rw [he,hf] at eq
  rw [eq,hE]
  exact ⟨exitLoss_nn hx ν hν hne hp sub,exitLoss_le hx ν hν hne hp sub⟩

theorem gain_pays_target {e z d b : ℝ} (he : 0.312 ≤ e) (hz : z ≤ 0.266)
    (hd : d ≤ e/2) (hb : b ≤ 0.012543) : b ≤ retainedGain e z d := by
  unfold retainedGain
  linarith only [he,hz,hd,hb,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hz)]

theorem upper_row (mixed : Exterior.MixedChart.Endpoints) (hν : IsMaxEntropyLimit ν)
    (h : eligibleRegion P) (hs : P.P ∉ L.removals)
    (lo : 0.312 ≤ E) (high : E < 0.4)
    (hu : U ∈ P.children) (hv : V ∈ P.children) (ne : U ≠ V)
    (hz : unused (P.outer U) + unused (P.outer V) ≤ z) (hi : z ≤ 0.266) :
    L.mixedTargets P ≤ upperGain P ν U V z ∧
    L.regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν P.P
      (L.mixedAward M P + regionalAdd L P (upperGain P ν U V z)/(Column.extCost:ℝ)) := by
  let W := remainingShore P U V
  let off := fun i => Stage.castShore i ≠ U ∧ Stage.castShore i ≠ V
  have sub : W ⊆ P.P := sdiff_subset
  obtain ⟨nn,cap⟩ := remaining_loss (hx:=hx) P ν hν h sub
  refine ⟨gain_pays_target lo hi cap (two_pole_targets L P h high.le hu hv ne hz hi).1,?_⟩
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
    obtain ⟨a,b⟩ := two_pole_sizes P hz hi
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
  have hy : (Column.y:ℝ) < E := (by norm_num [Column.y] : (Column.y:ℝ) < 0.312).trans_le lo
  apply regional_row L P mixed ν hν h hs hy high hp
  rw [hE] at demand cap lo high
  have quote := Stage.upper_quote L.regionList hx ν hν el hP hp lo high.le hi demand off big nn cap loss
  have ha : Stage.added L.regionList S = L.mixedTargets P := L.scheduled_sum P h _
  dsimp only at quote
  rw [ha,L.scheduled_toll P h,← hE] at quote
  exact quote

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.upper_row
