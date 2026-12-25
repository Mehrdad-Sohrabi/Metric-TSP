import Reservations.WallTerminalPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Each original direction sends to a unique retained head. Its
terminal mass pays at the head's arrival price when used in the
special list, and at its full price otherwise. The amount owed by
the old plan is measured only on uncleared, unerased directions.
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

theorem wall_assignment (f : rows → Piece (n+1) → ℝ) :
    (∑ D ∈ Ws, ∑ r ∈ rowsAt D, f r D) =
      ∑ r, if dest r ∈ Ws then f r (dest r) else 0 := by
  simp_rw [incomingRows,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_ite_eq]

theorem aggregate_fee :
    fees (K) (Ws) ≤ (∑ D ∈ Ws, sp D * Grid.excess x D) +
      ∑ r, if dest r ∈ Ws then hit r * (((C.fullPrescription T).links (E) hc ht).s (castPd r.1) - sp (dest r)) else 0 := by
  rw [← wall_assignment (T:=T) hn C L hc ht enable pick z
    (fun r D => hit r * (((C.fullPrescription T).links (E) hc ht).s (castPd r.1) - sp D)),← sum_add_distrib]
  exact sum_le_sum fun D hd => fee_from_rows (T:=T) hn C L hc ht enable pick z hd

theorem fixed_terminal {D : Piece (n+1)} (hd : D ∈ Ws) (on : chosen D) :
    fee D ≤ ∑ r ∈ rowsAt D, ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * hit r := by
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (E) hc ht (root) enable (other) pick
  obtain ⟨hr,_,_⟩ := procWalls_rule x (root) localR z hd
  obtain ⟨P,eq⟩ := wall_region (T:=T) hn C L hc ht enable pick z hd
  have sa : 0 ≤ sp D := by rw [← eq]; exact base_nn hc (root) P (by rwa [eq])
  exact sub_nonneg.mp ((mul_nonneg sa (sub_nonneg.mpr
    (total_lands (T:=T) hn C L hc ht enable pick z hd on))).trans
      (released (T:=T) hn C L hc ht enable pick z hd))

theorem overloaded_terminal {D : Piece (n+1)} (hd : D ∈ Ws)
    (big : RuleI hn C (por) (root) (aboveKeep (K) D) D) :
    fee D + sp D ≤ ∑ r ∈ rowsAt D, ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * hit r := by
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (E) hc ht (root) enable (other) pick
  obtain ⟨hr,_,_⟩ := procWalls_rule x (root) localR z hd
  obtain ⟨s,passed⟩ := big
  have sa : 0 ≤ sp D := by rw [← s.hR]; exact base_nn hc (root) s.R (by rwa [s.hR])
  rw [cutSum_splitPoint_lift (root) D hr] at passed
  have raw : cutSum x D - 1 < ∑ r ∈ rowsAt D, hit r := by
    refine passed.trans_le ?_
    unfold flexTotal
    have sub := flexible_lands (T:=T) hn C L hc ht enable pick z hd s
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
      (fun r _ _ => show 0 ≤ hit r from shares_nn C (E) hc ht (root) r.1 r.2 _))
    exact sum_le_sum fun r h =>
      (landing_mass (T:=T) hn C L hc ht enable pick z (sub h)).ge
  have gap : 1 ≤ (∑ r ∈ rowsAt D, hit r) - Grid.excess x D := by
    rw [Grid.excess,if_neg (show D ≠ univ from fun e => hr (e ▸ mem_univ _))]
    linarith only [raw]
  linarith only [mul_le_mul_of_nonneg_left gap sa,released (T:=T) hn C L hc ht enable pick z hd]

variable (en stop : Piece (n+1) → Prop)

def oldShare (r : rows) :=
  if eraseAt (T:=T) C L (root) en stop (castPd r.1,r.2) ∨ Cleared C (root) r.1 then 0
  else HeadSite.volume (adjOf C r.1) - spent hn C L hc ht (T:=T) (root) r

local notation "due" => oldShare (T:=T) hn C L hc ht en stop
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop (rule) z

theorem gain_floor (r : rows) :
    ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * (hit r - due r) ≤ gain r := by
  unfold oldShare
  split
  · rename_i off
    rw [sub_zero]
    rcases off with er|cl
    · exact erased_gain hn C L hc ht (T:=T) (root) en stop (rule) z r er
    exact cleared_gain hn C L hc ht (T:=T) (root) en stop (rule) z r cl
  rename_i on
  exact kept_gain hn C L hc ht (T:=T) (root) en stop (rule) z r
    (fun h => on (.inl h)) (fun h => on (.inr h))

def landingPrice (r : rows) := if dest r ∈ Ws then sp (dest r) else ((C.fullPrescription T).links (E) hc ht).s (castPd r.1)

local notation "atHead" => landingPrice (T:=T) hn C L hc ht enable pick z

def margin :=
  (∑ r, (atHead r * hit r - ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * due r)) -
    ∑ D ∈ Ws, sp D * Grid.excess x D

theorem margin_le :
    margin (T:=T) hn C L hc ht enable pick z en stop ≤
      terminalGain hn C L hc ht (T:=T) (root) en stop (rule) (fees) z := by
  have bound : (∑ r, (atHead r * hit r - ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * due r)) ≤
      ∑ r, (gain r - if dest r ∈ Ws then hit r * (((C.fullPrescription T).links (E) hc ht).s (castPd r.1) - sp (dest r)) else 0) := by
    refine sum_le_sum fun r _ => ?_
    unfold landingPrice
    split_ifs <;> linarith only [gain_floor (T:=T) hn C L hc ht enable pick z en stop r]
  conv at bound =>
    rhs
    rw [sum_sub_distrib]
  unfold margin terminalGain
  linarith only [bound,aggregate_fee (T:=T) hn C L hc ht enable pick z]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.margin_le
#print axioms Reservations.Laminar.ChainWalls.fixed_terminal
#print axioms Reservations.Laminar.ChainWalls.overloaded_terminal
