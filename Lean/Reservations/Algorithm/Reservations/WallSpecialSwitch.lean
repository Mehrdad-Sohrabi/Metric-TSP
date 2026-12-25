import Reservations.WallSwitchMean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! If the changed head is a special wall the switch allowance
covers the entire reference share. The new chain may already
have stopped at the very first child on which it diverged. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadT1
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (root : Fin n) (rule : RetRule n) (z : ℝ)
local notation "E" => everyEdge d hx
local notation "K" => procKeep x root rule z
local notation "M" => shares C (E) hc ht (T:=T) root
local notation "guided" => (fun j b => guide d (M j b))
local notation "W" => siteWeights C L hc ht (T:=T) root
local notation "lossAt" => chainLoss hn C (E) hc ht (T:=T)
local notation "att" => attachmentTotal C L hc ht (T:=T)
local notation "idx" => Fin (Fintype.card C.Edge)


variable (j : Fin (Fintype.card C.Edge)) (b : Bool)
local notation "F" => ofBands d hn
local notation "p" => sideNode hn (adjOf C j) b
local notation "raw" => cellOf hn C (guided) j b
local notation "site" => cellOf hn C (W) j b
local notation "delta" => diversion hn C L hc ht (T:=T) root rule z j b
local notation "step" => stepLoss hn C (E) hc ht (T:=T) (W) root j b
local notation "size" => (Finset.card (sideOf (adjOf C j) b))

local notation "old" => starW hn (keep:=K) (adjOf C j) (W j b) b
local notation "newHead" => starW hn (keep:=K) (adjOf C j) (guide d (M j b)) b

theorem special_switch (pos : 0 < M j b (old).val)
    (special : (newHead).val ∈ procWalls x root rule z)
    (different : (old) ≠ (newHead)) :
    ¬ Cleared C root j ∧ ∃ k < size,
      switchAt hn C L hc ht (T:=T) root j b k ∧
      z < switchCut hn C L hc ht (T:=T) root j b k ∧
      M j b (old).val ≤ switchCap hn C L hc ht (T:=T) root j b k := by
  exact change_bound hn C L hc ht (T:=T) root rule z j b pos different

local notation "u" => switchUnit hn C L hc ht (T:=T) root j b
local notation "cut" => switchCut hn C L hc ht (T:=T) root j b
def switchRow :=
  ∑ k ∈ range size, u k * (if z < cut k then 1 else 0)

local notation "budget" => switchRow hn C L hc ht (T:=T) root z j b

private theorem switchTerm_nn (k : ℕ) : 0 ≤ u k * (if z < cut k then (1:ℝ) else 0) :=
  mul_nonneg (switchUnit_nn hn C L hc ht (T:=T) root j b k) (ite_nonneg zero_le_one le_rfl)

theorem switchRow_nn : 0 ≤ budget :=
  sum_nonneg fun k _ => switchTerm_nn hn C L hc ht (T:=T) root z j b k

private theorem switchRow_hit {v : ℝ} (hit : ¬ Cleared C root j ∧ ∃ k < size,
      switchAt hn C L hc ht (T:=T) root j b k ∧ z < cut k ∧
      v ≤ switchCap hn C L hc ht (T:=T) root j b k) :
    ((C.fullPrescription T).links (E) hc ht).s (Fin.castAdd _ j) * v ≤ budget := by
  obtain ⟨free,k,hk,atK,cutK,cap⟩ := hit
  refine le_trans ?_ (single_le_sum (fun i _ => switchTerm_nn hn C L hc ht (T:=T) root z j b i)
    (mem_range.mpr hk))
  rw [if_pos cutK,mul_one,switchUnit,if_pos (And.intro free atK)]
  exact mul_le_mul_of_nonneg_left cap (((C.fullPrescription T).links (E) hc ht).pos _)

theorem switchRow_special (special : (newHead).val ∈ procWalls x root rule z)
    (different : (old) ≠ (newHead)) : ((C.fullPrescription T).links (E) hc ht).s (Fin.castAdd _ j) * M j b (old).val ≤ budget := by
  by_cases pos : 0 < M j b (old).val
  · exact switchRow_hit hn C L hc ht (T:=T) root z j b
      (special_switch hn C L hc ht (T:=T) root rule z j b pos special different)
  exact (mul_nonpos_of_nonneg_of_nonpos (((C.fullPrescription T).links (E) hc ht).pos _)
    (le_of_not_gt pos)).trans (switchRow_nn hn C L hc ht (T:=T) root z j b)

theorem switchRow_regular : ((C.fullPrescription T).links (E) hc ht).s (Fin.castAdd _ j) * delta ≤ budget := by
  by_cases pos : 0 < delta
  · exact switchRow_hit hn C L hc ht (T:=T) root z j b
      (switch_cap hn C L hc ht (T:=T) root rule z j b pos)
  exact (mul_nonpos_of_nonneg_of_nonpos (((C.fullPrescription T).links (E) hc ht).pos _)
    (le_of_not_gt pos)).trans (switchRow_nn hn C L hc ht (T:=T) root z j b)

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.special_switch
#print axioms Reservations.Laminar.ChainWalls.switchRow_special
