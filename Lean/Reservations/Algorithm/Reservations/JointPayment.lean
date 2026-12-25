import Reservations.JointTours
import Reservations.LinkReduction

/-!
# A common credit for the five pair coefficients

The positive list alone suffices to fund all the unchanged-cell and
window terms. It also frees the negative-site loss in the other four
coefficients. A supplementary tour is needed only when a comparison
claims a still larger saving.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)} (W : Realized L T)

def freed := (∑ i, max 0 (W.gain i)) - ∑ i, W.gain i

theorem freed_nn : 0 ≤ freed W :=
  sub_nonneg.mpr (sum_le_sum fun _ _ => le_max_right _ _)

theorem common_credit (hc : IsMetric c) (L : D.Schedules hx) :
    (P:ℝ)*ds*skippedExcess hc x D.u/2 +
    PairBudget.M*(Icap hc x D.u-(ds:ℝ)*Ucap hc x D.u)/2 - PairBudget.fee*Nsites L ≤
    (P:ℝ)*L.joint hc := by
  have hM : 0 ≤ PairBudget.M := by norm_num [PairBudget.M,P]
  let A := L.capBonus hc - (ds:ℝ)*Ucap hc x D.u/2
  have pos := le_max_left (0:ℝ) A
  have charge := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) A) hM
  unfold Bands.Schedules.joint PairBudget.fee PairBudget.M Nsites capBonus
  unfold A capBonus at pos charge
  unfold PairBudget.M at charge
  linear_combination charge + 3.74*pos

structure Additional where
  split : ℝ
  later : ℝ
  spokes : ℝ

def windowBalance (L : D.Schedules hx) (hc : IsMetric c) :=
  L.capBonus hc - (ds:ℝ)*Ucap hc x D.u/2

def floorPrice (L : D.Schedules hx) (hc : IsMetric c) :=
  (ds:ℝ)*skippedExcess hc x D.u/2

def steps (hc : IsMetric c) (a : Additional) : PairBudget.Gains :=
  ⟨L.joint hc,L.joint hc + freed W,floorPrice L hc + windowBalance L hc + a.split,
    floorPrice L hc + a.later,floorPrice L hc + a.spokes⟩

def allowanceTotal (a : Additional) := atSites L (retained W) + 7.30*freed W +
  13.51*a.split + 1.04*a.later + 2.70*a.spokes

theorem steps_cover (hc : IsMetric c) (a : Additional) :
    Coverage W hc (steps W hc a) (allowanceTotal W a) := by
  have h : 0 ≤ (P:ℝ)-17.25 := by norm_num [P]
  have b := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (windowBalance L hc)) h
  unfold Coverage PairBudget.Gains.sum steps allowanceTotal PairBudget.fee Nsites
  dsimp only
  unfold Bands.Schedules.joint floorPrice windowBalance PairBudget.M capBonus
  unfold windowBalance capBonus at b
  linear_combination b

def totalScore (hc : IsMetric c) (H : ℝ) := LinkReduction.score H W + L.joint hc

theorem by_score (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) :
    let m := metricData hn hc hx unit ht
    TourAt c (3/2 + m.D D.u - totalScore W hc (m.H D.u)) := by
  intro m
  apply (W.positive_joint hn hc unit ht).mono
  unfold totalScore LinkReduction.score
  dsimp only [m]
  linarith

theorem score_target (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀)
    (test : let m := metricData hn hc hx unit ht
      (margin:ℝ) + m.D D.u ≤ totalScore W hc (m.H D.u)) : DraftTour c x := by
  apply strict_of_uniform hc hx
  rw [unit,mul_one]
  apply (by_score W hn hc unit ht).mono
  dsimp only [uniform] at test ⊢
  linarith only [test]

theorem total_score_le (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) :
    let m := metricData hn hc hx unit ht
    totalScore W hc (m.H D.u) ≤ 3/2-tourOpt c + m.D D.u := by
  intro m
  have h := tourOpt_le hc (by_score W hn hc unit ht)
  dsimp only [m] at *
  linarith only [h]

end Reservations.Grid
