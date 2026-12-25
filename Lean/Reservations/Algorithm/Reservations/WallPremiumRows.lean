import Reservations.WallPremiumMean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Only a nonremoved head strictly below the original head
can carry a positive schedule premium. -/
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


variable (r : HeadTripod.Rows C)

theorem site_original (removed : prior r ∈ L.removals) :
    destination C r = prior r := by
  let single := procKeep_single x (root) (rule) z
  let p := sideNode hn (adjOf C r.1) r.2
  let k := Family.stopIdx (w:=W r.1 r.2) single p
  have stop : prior r = (cellOf hn C (W) r.1 r.2 k).val :=
    congrArg Subtype.val (Family.chain_eq_free (w:=W r.1 r.2) single p)
  rw [stop] at removed ⊢
  exact removed_starts hn C L (W) (site_prefers C L hc ht (T:=T) (root))
    r.1 r.2 k removed

theorem site_original_zero (eq : destination C r = prior r) : prev r = 0 := by
  unfold referencePremium
  rw [direct_price (hx:=hx) (T:=T) C hc ht r,eq,sub_self,mul_zero,max_self,ite_self]

def premiumRows := (univ : Finset (HeadTripod.Rows C)).filter fun q =>
  prior q ∈ Ws ∧ prior q ∉ L.removals ∧ destination C q ≠ prior q

theorem premium_sum :
    (∑ q, prev q) = ∑ q ∈ premiumRows (T:=T) hn C L hc ht enable pick z, prev q := by
  symm
  refine sum_subset (subset_univ _) ?_
  intro q _ hq
  by_cases wall : prior q ∈ Ws
  swap
  · rw [referencePremium,if_neg wall]
  apply site_original_zero (T:=T) hn C L hc ht enable pick z q
  by_cases rm : prior q ∈ L.removals
  · exact site_original (T:=T) hn C L hc ht enable pick z q rm
  exact not_not.mp fun ne => hq (mem_filter.mpr ⟨mem_univ _,wall,rm,ne⟩)

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.premium_sum
