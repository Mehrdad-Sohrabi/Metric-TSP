import Reservations.SpecialPoolCover
import Reservations.SiteHeadChildren
import Reservations.SiteHeadPrefix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The chain pool is evaluated on the uncleared schedule, with
the actual ledger as baseline. The change of ledger subtracts the
attachment volume exactly once. Compare at the same retention
before using the site-prefix bound at the initial retention. -/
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
local notation "guided" => (fun j b => guide d (M j b))
local notation "W" => siteWeights C L hc ht (T:=T) root
local notation "lossAt" => chainLoss hn C (E) hc ht (T:=T)
local notation "att" => attachmentTotal C L hc ht (T:=T)
local notation "idx" => Fin (Fintype.card C.Edge)


theorem pool_loss :
    (pool).loss ((C.fullPrescription T).links L hc ht).ledger.m =
      lossAt (K) (guided) root - att := by
  have changeLedger : (pool).loss ((C.fullPrescription T).links L hc ht).ledger.m =
      (pool).loss ((C.fullPrescription T).links (E) hc ht).ledger.m - att := by
    unfold PrimaryFlow.loss attachmentTotal
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun dd _ => ?_
    ring
  rw [changeLedger]
  apply congrArg (fun s => s - att)
  unfold PrimaryFlow.loss chainLoss
  rw [Fintype.sum_prod_type,Fin.sum_univ_add]
  have free (k : Fin (zeroEdges c T).card) :
      (∑ b : Bool, ((C.fullPrescription T).links (E) hc ht).s (Fin.natAdd (Fintype.card C.Edge) k) *
        (((C.fullPrescription T).links (E) hc ht).ledger.m (Fin.natAdd (Fintype.card C.Edge) k) -
        volume ((pool).a (Fin.natAdd (Fintype.card C.Edge) k,b)))) = 0 := by
    rw [full_s_free C (E) hc ht (T:=T) k]
    simp
  rw [sum_congr rfl fun k _ => free k,sum_const_zero,add_zero]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  have massEq := chainPoolAt_mass hn (keep:=K) (htop:=procKeep_top x root rule z)
    (hsingle:=procKeep_single x root rule z) C (E) hc ht hT root (j:=j) (b:=b) rfl
  exact congrArg (fun v => ((C.fullPrescription T).links (E) hc ht).s (Fin.castAdd _ j) *
    (((C.fullPrescription T).links (E) hc ht).ledger.m (Fin.castAdd _ j) - v)) massEq

/-- Additional retention avoids exactly this much potential loss
when the ranking of children is fixed to the site ranking. -/
def saved :=
  lossAt (initKeep x root (Retention.eta z)) (W) root - lossAt (K) (W) root

theorem saved_nn : 0 ≤ saved hn C L hc ht (T:=T) root rule z := by
  refine sub_nonneg.mpr (chainLoss_anti hn C (E) hc ht (initKeep_single x root _) ?_ (W) root)
  exact fun U h => (retProc_unfold _ _ U).mpr (.inl h)

def diversion (j : idx) (b : Bool) : ℝ :=
  max 0 (M j b (starW hn (keep:=K) (adjOf C j) (W j b) b).val -
    M j b (starW hn (keep:=K) (adjOf C j) (guide d (M j b)) b).val)

def diverted : ℝ :=
  ∑ j : idx, ∑ b : Bool, ((C.fullPrescription T).links (E) hc ht).s (Fin.castAdd _ j) *
    diversion hn C L hc ht (T:=T) root rule z j b

theorem loss_with_stops :
    (pool).loss ((C.fullPrescription T).links L hc ht).ledger.m +
      saved hn C L hc ht (T:=T) root rule z ≤
      prefixTotal hn C (E) hc ht (T:=T) (W) root z - att +
        diverted hn C L hc ht (T:=T) root rule z := by
  have gap : lossAt (K) (guided) root - lossAt (K) (W) root ≤
      diverted hn C L hc ht (T:=T) root rule z := by
    unfold chainLoss diverted
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    have diff (a b c : ℝ) : (a - b) - (a - c) = c - b := by ring
    rw [← mul_sub,diff]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (((C.fullPrescription T).links (E) hc ht).pos _)
  rw [pool_loss,saved]
  linarith only [gap,chainLoss_le_prefixTotal hn C (E) hc ht (T:=T) (W) root z]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.pool_loss
#print axioms Reservations.Laminar.ChainWalls.loss_with_stops
