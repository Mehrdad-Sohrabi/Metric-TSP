import Reservations.WallDirectGain
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Keep direct rows of any fixed list of regions separate.
The complementary directions return their old expected losses,
up to at most a single charge for switching heads. -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 9800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
  (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
  (en stop : Piece (n+1) → Prop) (rule : RetRule (n+1)) (z : ℝ)
local notation "root" => Fin.last n
local notation "sched" => everyEdge d hx
local notation "K" => procKeep x (root) rule z
local notation "M" => shares C (sched) hc ht (T:=T) (root)
local notation "W" => siteWeights C L hc ht (T:=T) (root)
local notation "takeAt" => terminalShare hn C (hx:=hx) hc ht (T:=T) (root) rule z
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop rule z
local notation "usedAt" => spent hn C L hc ht (T:=T) (root)
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))

local notation "start" => prefixBound hn C (sched) hc ht (T:=T) (W) (root)
local notation "stepValue" => prefixMajorant hn C (sched) hc ht (T:=T) (W) (root)
local notation "changeCost" => ChainWalls.switchTotal hn C L hc ht (T:=T) (root)
local notation "changeMean" => ChainWalls.switchMean hn C L hc ht (T:=T) (root)
local notation "avoid" => ChainWalls.diversion hn C L hc ht (T:=T) (root) rule z


theorem direction_prefix (j : Fin (Fintype.card C.Edge)) (b : Bool) :
    ((C.fullPrescription T).links (sched) hc ht).s (castPd j) *
      (((C.fullPrescription T).links (sched) hc ht).ledger.m (castPd j) -
        M j b (starW hn (keep:=K) (adjOf C j) (W j b) b).val) ≤ stepValue j b z := by
  have pos := ((C.fullPrescription T).links (sched) hc ht).pos (castPd j)
  unfold prefixMajorant
  by_cases cl : Cleared C (root) j
  · rw [if_pos cl]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (shares_nn C (sched) hc ht (root) _ _ _)) pos
  rw [if_neg cl]
  apply mul_le_mul_of_nonneg_left _ pos
  let p := sideNode hn (adjOf C j) b
  let node := cellOf hn C (W) j b
  let loss := stepLoss hn C (sched) hc ht (T:=T) (W) (root) j b
  let lim := cutoffOf hn C (W) (root) j b
  have eq : M j b (sideOf (adjOf C j) b) - M j b (starW hn (keep:=K) (adjOf C j) (W j b) b).val =
      ∑ k ∈ range (sideOf (adjOf C j) b).card,
        if (∀ i ≤ k, ¬ K (node i).val) then loss k else 0 :=
    Family.chain_telescope (w:=W j b) (procKeep_single x (root) rule z) p (M j b)
  have drop : M j b (sideOf (adjOf C j) b) -
      M j b (starW hn (keep:=K) (adjOf C j) (W j b) b).val ≤
      ∑ k ∈ range (sideOf (adjOf C j) b).card,
        loss k * (if z < lim k then 1 else 0) := by
    rw [eq]
    refine sum_le_sum fun k _ => ?_
    by_cases reach : ∀ i ≤ k, ¬ K (node i).val
    · have hlt : z < lim k := by
        apply lt_chainMin
        intro i hi
        exact not_initKeep_lt (fun h => reach i hi ((retProc_unfold _ _ _).mpr (.inl h)))
          (reached_free hn C (W) (root) j b cl i)
      rw [if_pos reach,if_pos hlt,mul_one]
    rw [if_neg reach]
    exact mul_nonneg (stepLoss_nonneg hn C (sched) hc ht (W) (root) j b k)
      (ite_nonneg zero_le_one le_rfl)
  unfold shares at drop ⊢
  unfold loss lim at drop
  linarith only [drop]

theorem recover_nn (r : HeadTripod.Rows C) :
    0 ≤ recover hn C L hc ht (T:=T) (root) en stop r := by
  have pos : 0 ≤ (adjOf C r.1).parent.price := (d.positive _).le
  unfold recover innerAdjust outerAdjust
  exact add_nonneg
    (mul_nonneg pos (ite_nonneg (ite_nonneg (sub_nonneg.mpr (spent_cap hn C L hc ht (T:=T) r))
      le_rfl) le_rfl))
    (mul_nonneg pos (ite_nonneg (ite_nonneg (volume_nn hx _) le_rfl) le_rfl))

def gap (r : HeadTripod.Rows C) :=
  ((C.fullPrescription T).links (sched) hc ht).s (castPd r.1) * avoid r.1 r.2

local notation "gapAt" => gap hn C L hc ht (T:=T) rule z

theorem direction_balance (r : HeadTripod.Rows C) :
    start r.1 r.2 - stepValue r.1 r.2 z ≤ gain r + gapAt r := by
  have promo := mul_le_mul_of_nonneg_left
    (show M r.1 r.2 (starW hn (keep:=K) (adjOf C r.1) (W r.1 r.2) r.2).val -
        takeAt r ≤ avoid r.1 r.2 from le_max_right _ _)
    (((C.fullPrescription T).links (sched) hc ht).pos (castPd r.1))
  unfold rowGain gap
  linarith only [promo,direction_prefix hn C L hc ht (T:=T) rule z r.1 r.2,
    recover_nn hn C L hc ht (T:=T) en stop r]

variable (Y : Finset (HeadTripod.Rows C))

def baseline := ∑ r ∈ Y, start r.1 r.2
def uncertain := ∑ r ∈ Y, stepValue r.1 r.2 z

theorem outside_balance :
    baseline hn C L hc ht (T:=T) Y - uncertain hn C L hc ht (T:=T) z Y ≤
      (∑ r ∈ Y, gain r) + changeCost z := by
  have cap : (∑ r ∈ Y, gapAt r) ≤ changeCost z := by
    refine le_trans ?_ (ChainWalls.diverted_le hn C L hc ht (T:=T) (root) rule z)
    have nn (r : HeadTripod.Rows C) : 0 ≤ gapAt r :=
      mul_nonneg (((C.fullPrescription T).links (sched) hc ht).pos _) (le_max_left _ _)
    refine (sum_le_sum_of_subset_of_nonneg (f:=(gapAt)) (subset_univ Y)
      (fun r _ _ => nn r)).trans ?_
    rw [Fintype.sum_prod_type]
    exact le_rfl
  unfold baseline uncertain
  rw [← sum_sub_distrib]
  refine le_trans ?_ (add_le_add le_rfl cap)
  rw [← sum_add_distrib]
  exact sum_le_sum fun r _ => direction_balance hn C L hc ht (T:=T) en stop rule z r

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.outside_balance
