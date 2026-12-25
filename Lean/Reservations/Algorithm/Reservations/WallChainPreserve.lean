import Reservations.WallChainCap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Rows which must retain the original routed credit. Their
entire share was previously erased, so they can pay the premium
on all of their terminal volume without further traffic. -/

noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open HeadSite HeadSite.Access HeadT1
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (r : HeadTripod.Rows C)
local notation "rt" => Fin.last n
local notation "edges" => everyEdge d hx
local notation "M" => shares C (edges) hc ht (T:=T) (rt)
local notation "W" => siteWeights C L hc ht (T:=T) (rt)
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))
local notation "node" => cellOf hn C (W) (Prod.fst r) (Prod.snd r)
local notation "capAt" => cutoffOf hn C (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "lostAt" => stepLoss hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "sp" => arrival hc d.u
local notation "localP" => birth hc d.u
local notation "initN" => sideNode hn (adjOf C (Prod.fst r)) (Prod.snd r)
local notation "size" => Finset.card (destination C r)
local notation "sched" => ofBands d hn

local notation "lostStep" => lost hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "used" => spent hn C L hc ht (T:=T) (rt) r
local notation "gap" => skipped hc d.u
local notation "share" => fun i => M (Prod.fst r) (Prod.snd r) (Subtype.val (node i))


variable (en : Piece (n+1) → Prop)
def preserve :=
  withoutPair L (rt) en (source C r) ∧ destination C r ∈ L.removals

def paidExtra :=
  ∑ q : HeadTripod.Rows C, if preserve C L q en then 0 else surcharge (T:=T) hn C L hc ht q

theorem paidExtra_nn : 0 ≤ paidExtra (T:=T) hn C L hc ht en :=
  sum_nonneg fun r _ => ite_nonneg le_rfl (surcharge_nn (T:=T) hn C L hc ht r)

theorem paidExtra_le : paidExtra (T:=T) hn C L hc ht en ≤ schedCost (T:=T) hn C L hc ht := by
  refine sum_le_sum fun q _ => ?_
  split
  · exact surcharge_nn (T:=T) hn C L hc ht q
  exact le_rfl

variable (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
    (z : ℝ)
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (edges) hc ht (rt) enable (other) pick
local notation "K" => procKeep x (rt) (rule) z
local notation "Ws" => procWalls x (rt) (rule) z
local notation "init" => initKeep x (rt) (Retention.eta z)
local notation "X" => siteHead (T:=T) hn C L hc ht enable pick z r
local notation "refP" => referencePremium (T:=T) hn C L hc ht enable pick z r
local notation "rawP" => terminalPremium (T:=T) hn C L hc ht enable pick z r
local notation "steps" => chainCharge (T:=T) hn C L hc ht r (binary z)
local notation "chg" => switchRow hn C L hc ht (T:=T) (rt) z (Prod.fst r) (Prod.snd r)

variable (stop : Piece (n+1) → Prop)
local notation "gain" => rowGain hn C L hc ht (T:=T) (rt) en stop (rule) z r
local notation "hit" => terminalShare hn C (hx:=hx) hc ht (T:=T) (rt) (rule) z r
local notation "D" => landing (T:=T) hn C L hc ht enable pick z r

theorem preserved_charge (omitRow : preserve C L r en) :
    rawP ≤ gain := by
  have erased : eraseAt (T:=T) C L (rt) en stop (castPd r.1,r.2) :=
    (HeadSite.Access.erased_iff C L (T:=T) (rt) en stop r).mpr (.inl omitRow)
  refine le_trans ?_ (erased_gain hn C L hc ht (T:=T) (rt) en stop (rule) z r erased)
  have hi : 0 ≤ hit := shares_nn C (edges) hc ht (rt) r.1 r.2 _
  unfold terminalPremium
  split
  swap
  · exact mul_nonneg (((C.fullPrescription T).links (edges) hc ht).pos _) hi
  rename_i wall
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (edges) hc ht (rt) enable (other) pick
  obtain ⟨hr,_,_⟩ := procWalls_rule x (rt) localR z wall
  obtain ⟨P,hP⟩ := wall_region (T:=T) hn C L hc ht enable pick z wall
  have sa : 0 ≤ sp D := by rw [← hP]; exact base_nn hc (rt) P (by rwa [hP])
  rw [mul_comm (hit)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ sa) hi

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.preserved_charge
