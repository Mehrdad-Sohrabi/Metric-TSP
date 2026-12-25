import Reservations.WallSpecialSwitch
import Reservations.WallTerminalMargin
import Reservations.WallOutside
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
The same first-switch charge pays both the improvement of the
chosen terminal share and its discount from the original price.
Only the premiums on the schedule's own chain remain.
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

def siteHead (r : HeadTripod.Rows C) :=
  (starW hn (keep:=K) (adjOf C r.1) (W r.1 r.2) r.2).val

local notation "prior" => siteHead (T:=T) hn C L hc ht enable pick z

def referencePremium (r : HeadTripod.Rows C) :=
  if prior r ∈ Ws then max 0 (M r.1 r.2 (prior r) *
    (((C.fullPrescription T).links (E) hc ht).s (castPd r.1) - sp (prior r))) else 0

def terminalPremium (r : HeadTripod.Rows C) :=
  if dest r ∈ Ws then hit r *
    (((C.fullPrescription T).links (E) hc ht).s (castPd r.1) - sp (dest r)) else 0

local notation "prev" => referencePremium (T:=T) hn C L hc ht enable pick z
local notation "nextFee" => terminalPremium (T:=T) hn C L hc ht enable pick z


variable (r : HeadTripod.Rows C)

theorem reference_nn : 0 ≤ prev r :=
  ite_nonneg (le_max_left _ _) le_rfl

theorem premium_direct (held : K (destination C r)) : nextFee r = 0 := by
  have eq : dest r = destination C r := congrArg Subtype.val
    (starOf_eq_of_keep hn (hsingle:=procKeep_single x (root) (rule) z)
      (adjOf C r.1) (clearedPor (T:=T) C (E) hc ht (root) r.1) (root) r.2 (k:=0) held)
  unfold terminalPremium
  rw [direct_price (T:=T) (hx:=hx) C hc ht r,eq,sub_self,mul_zero,ite_self]

theorem premium_shift :
    ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * (M r.1 r.2 (prior r) - hit r) +
      nextFee r ≤ prev r + sch r.1 r.2 := by
  have nn := reference_nn (T:=T) hn C L hc ht enable pick z r
  have pos := ((C.fullPrescription T).links (E) hc ht).pos (castPd r.1)
  have eq : hit r = M r.1 r.2 (dest r) := rfl
  by_cases wall : dest r ∈ Ws
  swap
  · rw [terminalPremium,if_neg wall,add_zero]
    refine le_trans ?_ (le_add_of_nonneg_left nn)
    refine le_trans ?_ (switchRow_regular hn C L hc ht (T:=T) (root) (rule) z r.1 r.2)
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) pos
  rw [terminalPremium,if_pos wall]
  by_cases same : prior r = dest r
  · rw [referencePremium,same,eq,sub_self,mul_zero,zero_add,if_pos wall]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right
      (switchRow_nn hn C L hc ht (T:=T) (root) z r.1 r.2))
  have cap : ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * M r.1 r.2 (prior r)
      ≤ sch r.1 r.2 :=
    switchRow_special hn C L hc ht (T:=T) (root) (rule) z r.1 r.2 wall
      (fun h => same (congrArg Subtype.val h))
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (E) hc ht (root) enable (other) pick
  obtain ⟨hr,_,_⟩ := procWalls_rule x (root) localR z wall
  obtain ⟨P,hP⟩ := wall_region (T:=T) hn C L hc ht enable pick z wall
  have nonneg : 0 ≤ sp (dest r) := by rw [← hP]; exact base_nn hc (root) P (by rwa [hP])
  have val : 0 ≤ hit r := shares_nn C (E) hc ht (root) r.1 r.2 _
  linarith only [cap,nn,mul_nonneg val nonneg]

variable (en stop : Piece (n+1) → Prop)
local notation "stepValue" => prefixMajorant hn C (E) hc ht (T:=T) (W) (root)
local notation "start" => prefixBound hn C (E) hc ht (T:=T) (W) (root)
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop (rule) z

theorem direction_premium :
    start r.1 r.2 - stepValue r.1 r.2 z + nextFee r ≤ gain r + prev r + sch r.1 r.2 := by
  have shift := premium_shift (T:=T) hn C L hc ht enable pick z r
  unfold siteHead at shift
  unfold rowGain
  linarith only [shift,direction_prefix hn C L hc ht (T:=T) (rule) z r.1 r.2,
    recover_nn hn C L hc ht (T:=T) en stop r]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.direction_premium
