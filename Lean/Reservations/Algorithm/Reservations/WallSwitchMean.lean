import Reservations.WallDiversion
import Reservations.SiteHeadShift
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The possible change of destination is charged only at the first
different choice. Its two prefix cutoffs must hold simultaneously.
The ordinary prefix uses the existing second-loss, skip and
continuation estimates for the actual schedule. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadT1
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
    (root : Fin n) (rule : RetRule n) (z : ℝ)
local notation "E" => everyEdge d hx
local notation "K" => procKeep x root rule z
local notation "pool" => procChainPool hn C (E) hc ht hT root rule z
local notation "M" => shares C (E) hc ht (T:=T) root
local notation "W" => siteWeights C L hc ht (T:=T) root
local notation "lossAt" => chainLoss hn C (E) hc ht (T:=T)
local notation "att" => attachmentTotal C L hc ht (T:=T)
local notation "idx" => Fin (Fintype.card C.Edge)


def switchUnit (j : Fin (Fintype.card C.Edge)) (b : Bool) (k : ℕ) : ℝ :=
  if ¬ Cleared C root j ∧ switchAt hn C L hc ht (T:=T) root j b k then
    ((C.fullPrescription T).links (E) hc ht).s (Fin.castAdd _ j) * switchCap hn C L hc ht (T:=T) root j b k
  else 0

local notation "u" => switchUnit hn C L hc ht (T:=T) root
local notation "cut" => switchCut hn C L hc ht (T:=T) root
local notation "rng" => (fun j b => range (Finset.card (sideOf (adjOf C j) b)))

theorem switchUnit_nn (j : Fin (Fintype.card C.Edge)) (b : Bool) (k : ℕ) : 0 ≤ u j b k :=
  ite_nonneg (mul_nonneg (((C.fullPrescription T).links (E) hc ht).pos _)
    (shares_nn C (E) hc ht root j b _)) le_rfl

def switchSum (f : ℝ → ℝ) :=
  ∑ j : idx, ∑ b : Bool, ∑ k ∈ rng j b, u j b k * f (cut j b k)

local notation "charge" => switchSum hn C L hc ht (T:=T) root

def switchTotal := charge (fun a => if z < a then 1 else 0)

def switchMean := charge (fun a => min 1 (max 0 a))

local notation "due" => switchTotal hn C L hc ht (T:=T) root
local notation "mean" => switchMean hn C L hc ht (T:=T) root

theorem diverted_le :
    diverted hn C L hc ht (T:=T) root rule z ≤ due z := by
  unfold diverted switchTotal switchSum
  refine sum_le_sum fun j _ => sum_le_sum fun b _ => ?_
  have nn k : 0 ≤ u j b k * (if z < cut j b k then (1:ℝ) else 0) :=
    mul_nonneg (switchUnit_nn hn C L hc ht (T:=T) root j b k) (ite_nonneg zero_le_one le_rfl)
  by_cases pos : 0 < diversion hn C L hc ht (T:=T) root rule z j b
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (((C.fullPrescription T).links (E) hc ht).pos _)
      (le_of_not_gt pos)).trans (sum_nonneg fun k _ => nn k)
  obtain ⟨free,k,hk,atK,cutK,cap⟩ := switch_cap hn C L hc ht (T:=T) root rule z j b pos
  refine le_trans ?_ (single_le_sum (fun i _ => nn i) (mem_range.mpr hk))
  rw [if_pos cutK,mul_one,switchUnit,if_pos (And.intro free atK)]
  exact mul_le_mul_of_nonneg_left cap (((C.fullPrescription T).links (E) hc ht).pos _)

private theorem averages {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (bound : ∀ i ∈ S, IntervalIntegrable (f i) MeasureTheory.volume 0 1 ∧
      (∫ z in (0:ℝ)..1, f i z) ≤ g i) :
    IntervalIntegrable (fun z => ∑ i ∈ S, f i z) MeasureTheory.volume 0 1 ∧
      (∫ z in (0:ℝ)..1, ∑ i ∈ S, f i z) ≤ ∑ i ∈ S, g i := by
  constructor
  · have h := IntervalIntegrable.sum S fun i hi => (bound i hi).1
    convert h using 1
    funext z
    simp [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum fun i hi => (bound i hi).1]
  exact sum_le_sum fun i hi => (bound i hi).2

theorem switch_average :
    IntervalIntegrable (due) MeasureTheory.volume 0 1 ∧
      (∫ z in (0:ℝ)..1, due z) ≤ mean := by
  unfold switchTotal switchMean switchSum
  apply averages
  intro j _
  apply averages
  intro b _
  apply averages
  intro k _
  refine ⟨(stepFn_integrable (cut j b k)).const_mul (u j b k),?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (step_integral_le _) (switchUnit_nn hn C L hc ht (T:=T) root j b k)

def lossBound :=
  prefixTotal hn C (E) hc ht (T:=T) (W) root z - att + due z

theorem bound_with_stops :
    (pool).loss ((C.fullPrescription T).links L hc ht).ledger.m +
      saved hn C L hc ht (T:=T) root rule z ≤ lossBound hn C L hc ht (T:=T) root z :=
  (loss_with_stops hn C L hc ht hT root rule z).trans
    (add_le_add le_rfl (diverted_le hn C L hc ht (T:=T) root rule z))

theorem loss_average :
    IntervalIntegrable (lossBound hn C L hc ht (T:=T) root) MeasureTheory.volume 0 1 ∧
      (∫ z in (0:ℝ)..1, lossBound hn C L hc ht (T:=T) root z) ≤
        clearedTotal C (E) hc ht (T:=T) root + reachedLoss hn C (E) hc ht (T:=T) (W) root -
          att + mean := by
  have h := prefixTotal_integrable hn C (E) hc ht (T:=T) (W) root
  have e := intervalIntegrable_const (a := (0:ℝ)) (b := (1:ℝ))
    (μ := MeasureTheory.volume) (c := att)
  obtain ⟨f,g⟩ := switch_average hn C L hc ht (T:=T) root
  refine ⟨(h.sub e).add f,?_⟩
  unfold lossBound
  rw [intervalIntegral.integral_add (h.sub e) f,intervalIntegral.integral_sub h e,
    intervalIntegral.integral_const,sub_zero,one_smul]
  have q := prefixTotal_integral_le hn C (E) hc ht (T:=T) (W) root
  rw [prefixCost_eq] at q
  exact add_le_add (sub_le_sub q le_rfl) g

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.loss_average
