import Reservations.WallChainPreserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Keep the original credit on direct retained rows. Only the
other rows need the continuation price, which is bounded after
averaging by a single sum over all physical directions.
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

local notation "flatFee" => fixedBase (T:=T) hn C L hc ht enable pick
local notation "refBill" => referenceBill (T:=T) hn C L hc ht enable pick

variable (en stop : Piece (n+1) → Prop) (A : Finset d.Region)
local notation "stepValue" => prefixMajorant hn C (E) hc ht (T:=T) (W) (root)
local notation "start" => prefixBound hn C (E) hc ht (T:=T) (W) (root)
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop (rule) z
local notation "credit" => directCredit hn C L hc ht (T:=T) en stop (rule) z
local notation "globalGain" => terminalGain hn C L hc ht (T:=T) (root) en stop (rule) (fees)
local notation "rest" => univ \ originalRows C A
local notation "unclaimed" => univ \ originalRows C A
local notation "used" => spent hn C L hc ht (T:=T) (root)
local notation "charge" => chainCharge hn C L hc ht (T:=T)
local notation "slack" => surcharge (T:=T) hn C L hc ht
local notation "more" => paidExtra (T:=T) hn C L hc ht en
def activeRows := (univ \ originalRows C A).filter fun q => ¬ preserve C L q en
local notation "eligible" => activeRows C L en A
def chainReserve := ∑ r ∈ (eligible), (adjOf C r.1).parent.price * used r
def chainUncertain (t : ℝ) := ∑ r ∈ (eligible), charge r (binary t)
local notation "reserve" => chainReserve (T:=T) hn C L hc ht en A
local notation "allow" => chainUncertain (T:=T) hn C L hc ht en A


theorem grouped_chain (hz : 0 < z) (held : ∀ P ∈ A, K P.P) :
    (∑ P ∈ A, credit P) + reserve ≤ globalGain z + flatFee z + changeCost z + (allow) z := by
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
  have old : reserve - (allow) z + (∑ r ∈ (rest), nextFee r) ≤
      (∑ r ∈ (rest), gain r) + changeCost z := by
    refine le_trans ?_ (add_le_add le_rfl cap)
    unfold chainReserve chainUncertain activeRows
    rw [sum_filter,sum_filter,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    by_cases h : preserve C L r en
    · rw [if_neg (not_not.mpr h),if_neg (not_not.mpr h),sub_zero,zero_add]
      exact (preserved_charge (T:=T) hn C L hc ht r en enable pick z stop h).trans
        (le_add_of_nonneg_right (switchRow_nn hn C L hc ht (T:=T) (root) z r.1 r.2))
    rw [if_pos h,if_pos h]
    exact chain_row_balance (T:=T) hn C L hc ht r enable pick z en stop hz
  have paid : fees (K) (Ws) ≤ flatFee z + ∑ r, nextFee r :=
    aggregate_fee (T:=T) hn C L hc ht enable pick z
  have part := sum_sdiff (f:=fun r => gain r) (subset_univ (originalRows C A))
  have ppart := sum_sdiff (f:=(nextFee)) (subset_univ (originalRows C A))
  rw [direct_disjoint]
  unfold terminalGain
  linarith only [part,ppart,zero,old,paid]


theorem unclaimed_average :
    IntervalIntegrable (allow) MeasureTheory.volume 0 1 ∧
    (∫ t in (0:ℝ)..1, allow t) ≤ reserve + more := by
  have hi (r : rows) (_ : r ∈ (eligible)) := (chain_average (T:=T) hn C L hc ht r).1
  constructor
  · have h := IntervalIntegrable.sum (eligible) hi
    unfold chainUncertain
    convert h using 1
    funext t
    simp [Finset.sum_apply]
  have cap : (∑ r ∈ (eligible), slack r) ≤ more := by
    have sub : (eligible) ⊆ (univ : Finset (rows)).filter (fun r => ¬ preserve C L r en) :=
      fun r h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    refine (sum_le_sum_of_subset_of_nonneg (f:=(slack)) sub (fun r _ _ =>
      surcharge_nn (T:=T) hn C L hc ht r)).trans ?_
    rw [sum_filter,paidExtra]
    exact sum_le_sum fun r _ => by by_cases off : preserve C L r en <;> simp [off]
  unfold chainUncertain chainReserve
  rw [intervalIntegral.integral_finsetSum hi]
  refine le_trans ?_ (add_le_add le_rfl cap)
  rw [← sum_add_distrib]
  exact sum_le_sum fun r _ => (chain_average (T:=T) hn C L hc ht r).2.trans_eq
    (row_charge_eq (T:=T) hn C L hc ht r)

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.grouped_chain
#print axioms Reservations.Laminar.ChainWalls.unclaimed_average
