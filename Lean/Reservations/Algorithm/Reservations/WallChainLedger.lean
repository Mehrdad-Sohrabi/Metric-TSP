import Reservations.WallChainCutoff
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Telescope the surviving volume valued at each cell's own
arrival price. An initial stop releases any unused discount.
The local loss uses the parent cutoff and the onward charge
requires the child cutoff as well.
-/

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

def pricedMass (U : Piece (n+1)) :=
  (if init U then ((C.fullPrescription T).links (edges) hc ht).s (castPd r.1)
   else sp U) * M r.1 r.2 U

local notation "value" => pricedMass (T:=T) C hc ht (hx:=hx) r z

theorem discounted_step (live : ¬ Cleared C (rt) r.1) (hz : 0 < z)
    (i : ℕ) (prior : ∀ k ≤ i, ¬ K (node k).val) :
    value (node i).val - value (node (i+1)).val ≤
      chainStep (T:=T) hn C L hc ht r (binary z) i := by
  have earlier (k) (hk : k ≤ i) : ¬ init (node k).val :=
    fun h => prior k hk ((retProc_unfold _ _ _).mpr (.inl h))
  have trigger (k) (h : ¬ init (node k).val) :
      z < aOf hn C (W) (rt) r.1 r.2 k :=
    not_initKeep_lt h (reached_free hn C (W) (rt) r.1 r.2 live k)
  have active : z < capAt i := lt_chainMin (fun k hk => trigger k (earlier k hk))
  have drop : lostAt i = M r.1 r.2 (node i).val - M r.1 r.2 (node (i+1)).val := rfl
  unfold pricedMass chainStep binary
  rw [if_neg (earlier i le_rfl),if_pos active,mul_one]
  by_cases last : init (node (i+1)).val
  · rw [if_pos last]
    have rate := paid_below (T:=T) hn C L hc ht r live (hz.trans active)
    have c := (step_coefficients (T:=T) hn C L hc ht r live (hz.trans active)).2
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg c (ite_nonneg zero_le_one le_rfl)))
    rw [drop]
    linarith only [mul_le_mul_of_nonneg_right rate
      (shares_nn C (edges) hc ht (T:=T) (rt) r.1 r.2 (node (i+1)).val)]
  have later : z < capAt (i+1) := lt_min active (trigger _ last)
  rw [if_neg last,if_pos later,mul_one,drop,paid_descent (T:=T) hn C L hc ht r live (hz.trans later)]
  exact le_of_eq (by ring)

theorem discounted_path (live : ¬ Cleared C (rt) r.1) (hz : 0 < z) :
    value (destination C r) - value (X) ≤ steps := by
  have h : value (destination C r) - value (X) =
      ∑ i ∈ range size, if (∀ k ≤ i, ¬ K (node k).val) then
        value (node i).val - value (node (i+1)).val else 0 :=
    Family.chain_telescope (w:=W r.1 r.2) (procKeep_single x (rt) (rule) z) (initN) (value)
  rw [h,chainCharge,if_neg live]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i prior
    exact discounted_step (T:=T) hn C L hc ht r enable pick z live hz i prior
  exact charged_step_nn (T:=T) hn C L hc ht r live hz.le i

theorem initial_value (live : ¬ Cleared C (rt) r.1) :
    value (destination C r) = ((C.fullPrescription T).links (edges) hc ht).s (castPd r.1) *
      ((C.fullPrescription T).links (edges) hc ht).ledger.m (castPd r.1) := by
  have full : M r.1 r.2 (destination C r) =
      ((C.fullPrescription T).links (edges) hc ht).ledger.m (castPd r.1) :=
    massIn_side_eq C (edges) hc ht (rt) r.1 r.2 live
  rw [pricedMass,full,← direct_price (T:=T) (hx:=hx) C hc ht r,ite_self]

theorem terminal_value :
    value (X) + refP =
      ((C.fullPrescription T).links (edges) hc ht).s (castPd r.1) * M r.1 r.2 (X) := by
  have single := procKeep_single x (rt) (rule) z
  have kept : K (X) := starW_keep hn (hsingle:=single) (adjOf C r.1) (W r.1 r.2) r.2
  unfold pricedMass referencePremium
  by_cases fast : init (X)
  · have off : X ∉ Ws := fun h => (mem_specialCells.mp h).2 fast
    rw [if_pos fast,if_neg off,add_zero]
  have wall : X ∈ Ws := mem_specialCells.mpr ⟨kept,fast⟩
  obtain ⟨P,hP⟩ := wall_region (T:=T) hn C L hc ht enable pick z wall
  have sub : P.P ⊆ destination C r := by
    rw [hP]
    exact (sched).le_iff.mp (Family.chain_le (w:=W r.1 r.2) single (initN))
  have price : sp (X) ≤ ((C.fullPrescription T).links (edges) hc ht).s (castPd r.1) := by
    rw [paid_price,← hP]
    exact price_mono hc P (HeadSite.Access.destination_mem C r) sub
  rw [if_neg fast,if_pos wall,max_eq_right
    (mul_nonneg (shares_nn C (edges) hc ht (T:=T) (rt) r.1 r.2 (X)) (sub_nonneg.mpr price))]
  ring

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.discounted_path
#print axioms Reservations.Laminar.ChainWalls.terminal_value
