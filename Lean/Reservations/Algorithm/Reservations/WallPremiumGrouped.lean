import Reservations.WallPremium
import Reservations.WallGrouped
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Reprice the whole list of special walls using the schedule's own
directions for every premium. The arrival-price terms still use
exactly the selected walls. A designated direct row has no premium.
-/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open HeadSite HeadSite.Access HeadT1
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
    (z : ℝ)
local notation "root" => Fin.last n
local notation "E" => everyEdge d hx
local notation "por" => portionAt (T:=T) C (E) hc ht
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (E) hc ht (root) enable (other) pick
local notation "K" => procKeep x (root) (rule) z
local notation "Ws" => procWalls x (root) (rule) z
local notation "hit" => terminalShare hn C (hx:=hx) hc ht (T:=T) (root) (rule) z
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))
local notation "sp" => arrival hc d.u
local notation "chosen" => fixed (T:=T) hn C L hc ht enable pick (K)
local notation "fee" => unitFee (T:=T) hn C L hc ht enable pick (K)
local notation "massAt" => HeadTripod.lands (T:=T) C (E) hc ht (root)
local notation "weights" => commonW (T:=T) C (E) hc ht (root)
local notation "dest" => landing (T:=T) hn C L hc ht enable pick z
local notation "rowsAt" => incomingRows (T:=T) hn C L hc ht enable pick z
local notation "fees" => bill (T:=T) hn C L hc ht enable pick
local notation "rows" => HeadTripod.Rows C

local notation "M" => shares C (E) hc ht (T:=T) (root)
local notation "W" => siteWeights C L hc ht (T:=T) (root)
local notation "sch" => switchRow hn C L hc ht (T:=T) (root) z

local notation "prior" => siteHead (T:=T) hn C L hc ht enable pick z

local notation "prev" => referencePremium (T:=T) hn C L hc ht enable pick z
local notation "nextFee" => terminalPremium (T:=T) hn C L hc ht enable pick z

local notation "changeCost" => switchTotal hn C L hc ht (T:=T) (root)
local notation "changeMean" => switchMean hn C L hc ht (T:=T) (root)

def fixedBase := ∑ D ∈ Ws, sp D * Grid.excess x D

def referenceBill :=
  fixedBase (T:=T) hn C L hc ht enable pick z + ∑ r, prev r

local notation "flatFee" => fixedBase (T:=T) hn C L hc ht enable pick
local notation "refBill" => referenceBill (T:=T) hn C L hc ht enable pick

variable (en stop : Piece (n+1) → Prop) (A : Finset d.Region)
local notation "stepValue" => prefixMajorant hn C (E) hc ht (T:=T) (W) (root)
local notation "start" => prefixBound hn C (E) hc ht (T:=T) (W) (root)
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop (rule) z
local notation "credit" => directCredit hn C L hc ht (T:=T) en stop (rule) z
local notation "globalGain" => terminalGain hn C L hc ht (T:=T) (root) en stop (rule) (fees)
local notation "rest" => univ \ originalRows C A
local notation "reserve" => baseline hn C L hc ht (T:=T) (rest)
local notation "allow" => fun t => uncertain hn C L hc ht (T:=T) t (rest)


theorem referenceBill_nn : 0 ≤ refBill z := by
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (E) hc ht (root) enable (other) pick
  refine add_nonneg (sum_nonneg fun D hd => ?_)
    (sum_nonneg fun r _ => reference_nn (T:=T) hn C L hc ht enable pick z r)
  obtain ⟨hr,_,_⟩ := procWalls_rule x (root) localR z hd
  obtain ⟨P,hP⟩ := wall_region (T:=T) hn C L hc ht enable pick z hd
  rw [← hP]
  exact mul_nonneg (base_nn hc (root) P (by rwa [hP])) (HeadPole.parent_excess_nn P hx)

theorem reference_integrable : IntervalIntegrable (refBill) MeasureTheory.volume 0 1 := by
  have flat : Retention.FallsBetween (keepBreaks x (root)) (refBill) := by
    intro t u _ tu _ free
    have sameK := procKeep_const x (root) (rule) tu free
    have sameW := procWalls_const x (root) (rule) tu free
    apply le_of_eq
    unfold referenceBill fixedBase referencePremium siteHead
    rw [sameK,sameW]
  exact flat.integrable (fun t _ => referenceBill_nn (T:=T) hn C L hc ht enable pick t)

theorem grouped_premium (held : ∀ P ∈ A, K P.P) :
    (∑ P ∈ A, credit P) + reserve ≤ globalGain z + refBill z + changeCost z + (allow) z := by
  have zero : (∑ r ∈ originalRows C A, nextFee r) = 0 := by
    refine sum_eq_zero fun r h => premium_direct (T:=T) hn C L hc ht enable pick z r ?_
    obtain ⟨P,hP,eq⟩ := mem_image.mp (mem_filter.mp h).2
    rw [← eq]
    exact held P hP
  have cap : (∑ r ∈ (rest), sch r.1 r.2) ≤ changeCost z := by
    refine (sum_le_sum_of_subset_of_nonneg (f:=fun r : rows => sch r.1 r.2)
      (subset_univ _) (fun r _ _ => switchRow_nn hn C L hc ht (T:=T) (root) z r.1 r.2)).trans ?_
    rw [Fintype.sum_prod_type]
    exact le_rfl
  have priorCap : (∑ r ∈ (rest), prev r) ≤ ∑ r, prev r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun r _ _ => reference_nn (T:=T) hn C L hc ht enable pick z r)
  have old : reserve - (allow) z + (∑ r ∈ (rest), nextFee r) ≤
      (∑ r ∈ (rest), gain r) + (∑ r, prev r) + changeCost z := by
    refine le_trans ?_ (add_le_add (add_le_add le_rfl priorCap) cap)
    unfold HeadSite.Access.baseline uncertain
    rw [← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun r _ => direction_premium (T:=T) hn C L hc ht enable pick z r en stop
  have paid : fees (K) (Ws) ≤ flatFee z + ∑ r, nextFee r :=
    aggregate_fee (T:=T) hn C L hc ht enable pick z
  have part := sum_sdiff (f:=fun r => gain r) (subset_univ (originalRows C A))
  have ppart := sum_sdiff (f:=(nextFee)) (subset_univ (originalRows C A))
  rw [direct_disjoint]
  unfold terminalGain referenceBill
  linarith only [part,ppart,zero,old,paid]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.grouped_premium
