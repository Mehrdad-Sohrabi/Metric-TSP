import Reservations.WallTerminalRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Pay an actual wall's premiums from arriving terminal shares.
No direction is assigned to two walls, even if it visits both.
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

def landing (r : HeadTripod.Rows C) :=
  (starOf hn (keep:=K) (paidAdj C r.1) (weights r.1) (root) r.2).val

local notation "dest" => landing (T:=T) hn C L hc ht enable pick z

def incomingRows (D : Piece (n+1)) :=
  (univ : Finset (HeadTripod.Rows C)).filter fun r => dest r = D

local notation "rowsAt" => incomingRows (T:=T) hn C L hc ht enable pick z

variable {D : Piece (n+1)}

theorem landing_mass {r : HeadTripod.Rows C} (hr : r ∈ rowsAt D) : hit r = massAt r D := by
  rw [← (mem_filter.mp hr).2]
  rfl

theorem wall_region (hd : D ∈ Ws) : ∃ P : d.Region, P.P = D := by
  by_cases on : chosen D
  · exact ⟨on.choose.R,on.choose.hR⟩
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (E) hc ht (root) enable (other) pick
  obtain ⟨_,_,held⟩ := procWalls_rule x (root) localR z hd
  obtain ⟨P,hP,_⟩ := common_of_rule (T:=T) hn C L hc ht enable pick (K) D held on
  exact ⟨P,hP⟩

theorem landing_floor (hd : D ∈ Ws) {r : HeadTripod.Rows C} (hr : r ∈ rowsAt D) :
    sp D ≤ ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) := by
  obtain ⟨P,eq⟩ := wall_region (T:=T) hn C L hc ht enable pick z hd
  have sub : P.P ⊆ sideOf (paidAdj C r.1) r.2 := by
    rw [eq,← (mem_filter.mp hr).2]
    exact starOf_sub hn (hsingle:=procKeep_single x (root) (rule) z)
      (paidAdj C r.1) (weights r.1) (root) r.2
  rw [paid_price,← eq]
  exact price_mono hc P (HeadSite.Access.destination_mem C r) sub

theorem flexible_lands (hd : D ∈ Ws) (s : WallSplit C D) :
    flexDirs hn C (por) (root) (aboveKeep (K) D) D s.R s.a s.a' ⊆ rowsAt D := by
  intro r hr
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact (starOf_eq_iff_above hn (procKeep_single x (root) (rule) z)
    (paidAdj C r.1) (weights r.1) (root) r.2 (by rw [← s.hR]; exact s.R.upper.nonempty)
    (mem_specialCells.mp hd).1).mpr (mem_filter.mp hr).2.1

theorem total_lands (hd : D ∈ Ws) (on : chosen D) :
    Grid.excess x D ≤ ∑ r ∈ rowsAt D, hit r := by
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (E) hc ht (root) enable (other) pick
  obtain ⟨hr,_,_⟩ := procWalls_rule x (root) localR z hd
  let s := on.choose
  have pass := selected_pass (T:=T) hn C L hc ht enable pick (K) D hr s on.choose_spec
  have big := pass.1
  rw [s.hR] at big
  rw [Grid.excess,if_neg (show D ≠ univ from fun e => hr (e ▸ mem_univ _))]
  refine big.trans ?_
  unfold flexTotal
  have sub := flexible_lands (T:=T) hn C L hc ht enable pick z hd s
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun r _ _ => show 0 ≤ hit r from shares_nn C (E) hc ht (root) r.1 r.2 _))
  exact sum_le_sum fun r h =>
    (landing_mass (T:=T) hn C L hc ht enable pick z (sub h)).ge

theorem fee_from_rows (hd : D ∈ Ws) :
    fee D ≤ sp D * Grid.excess x D +
      ∑ r ∈ rowsAt D, hit r * (((C.fullPrescription T).links (E) hc ht).s (castPd r.1) - sp D) := by
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (E) hc ht (root) enable (other) pick
  obtain ⟨hr,_,_⟩ := procWalls_rule x (root) localR z hd
  obtain ⟨P,eq⟩ := wall_region (T:=T) hn C L hc ht enable pick z hd
  have sa : 0 ≤ sp D := by rw [← eq]; exact base_nn hc (root) P (by rwa [eq])
  have ex : 0 ≤ Grid.excess x D := by
    rw [Grid.excess,if_neg (show D ≠ univ from fun e => hr (e ▸ mem_univ _))]
    exact sub_nonneg.mpr (hx.2.2 _ (by rw [← eq]; exact P.upper.nonempty)
      (fun e => hr (e ▸ mem_univ _)))
  have nn (r : HeadTripod.Rows C) (h : r ∈ rowsAt D) :
      0 ≤ hit r * (((C.fullPrescription T).links (E) hc ht).s (castPd r.1) - sp D) :=
    mul_nonneg (shares_nn C (E) hc ht (root) r.1 r.2 _)
      (sub_nonneg.mpr (landing_floor (T:=T) hn C L hc ht enable pick z hd h))
  unfold unitFee
  refine max_le (add_nonneg (mul_nonneg sa ex) (sum_nonneg nn)) (add_le_add le_rfl ?_)
  by_cases on : chosen D
  · rw [dif_pos on]
    unfold premium
    have sub := flexible_lands (T:=T) hn C L hc ht enable pick z hd on.choose
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun r h _ => nn r h))
    refine sum_le_sum fun r h => ?_
    rw [landing_mass (T:=T) hn C L hc ht enable pick z (sub h)]
  rw [dif_neg on]
  exact sum_nonneg nn

theorem released (hd : D ∈ Ws) :
    sp D * ((∑ r ∈ rowsAt D, hit r) - Grid.excess x D) ≤
      (∑ r ∈ rowsAt D, ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * hit r) - fee D := by
  have upper := fee_from_rows (T:=T) hn C L hc ht enable pick z hd
  simp_rw [mul_sub] at upper
  rw [sum_sub_distrib,← sum_mul] at upper
  have comm : (∑ r ∈ rowsAt D, ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * hit r) =
      ∑ r ∈ rowsAt D, hit r * ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) := sum_congr rfl fun _ _ => mul_comm _ _
  rw [comm]
  linarith only [upper]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.total_lands
#print axioms Reservations.Laminar.ChainWalls.released
