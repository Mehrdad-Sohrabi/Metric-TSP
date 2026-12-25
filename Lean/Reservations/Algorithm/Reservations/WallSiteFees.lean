import Reservations.WallRebate
import Reservations.SiteMaskedPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
A previously muted tail and a geometric restoration refund never
charge the same endpoint. Their union incurs at most one restoration.
-/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar
open Laminar.HeadSite.Access
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} (H : Z.Selection)
  (far : Fin L.m → Piece (n+1) → ℝ) (en : Fin L.m → Piece (n+1) → Prop)
local notation "𝕣" => Fin.last n

def restoreAt (i : Fin L.m) (U : Piece (n+1)) :=
  if 𝕣 ∉ U ∧ (geometricStop L U ∨ (¬en i U ∧ H.outgoing i U + far i U = 0))
  then (gamma:ℝ) * HeadT1.restore (Grid.excess x U) else 0

def restorePair (i : Fin L.m) :=
  H.restoreAt far en i (L.U i) + H.restoreAt far en i (L.V i)

theorem restoreAt_eq (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    H.restoreAt far en i U =
      (gamma:ℝ)*mutedRestore L (𝕣) (extraEnabled L en) (H.stopAt far) U +
        H.lowAt far en i U := by
  have hm : U ∈ L.removals := mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  rw [mutedRestore,muted,H.stop_eq i hu,extra_enabled en i hu,lowAt,restoreAt]
  by_cases hr : 𝕣 ∈ U <;> by_cases hg : geometricStop L U <;>
    by_cases he : en i U <;> by_cases ho : H.outgoing i U + far i U = 0 <;>
    simp [hr,hg,he,ho,hm]

theorem restorePair_sum (hc : IsMetric c) :
    atSites L (H.restorePair far en) =
      (gamma:ℝ)*mutedTotal L hc (𝕣) (extraEnabled L en) (H.stopAt far) +
        atSites L (H.lowRefund far en) := by
  rw [mutedTotal,L.sum_removed hc,mul_sum,atSites,atSites,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [restorePair,lowRefund,H.restoreAt_eq far en i (U:=L.U i) (mem_insert_self _ _),
    H.restoreAt_eq far en i (U:=L.V i) (mem_insert_of_mem (mem_singleton_self _))]
  ring

end Reservations.Assembly.SiteRequests.Selection
end

noncomputable section
namespace Reservations.Manuscript
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Laminar.HeadSite Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs)) {K₀ : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) hx
variable {Z : SiteRequests (provided (ProjectionBound.band c x s hs) hx)}
  (H : Z.Selection) (far : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ)
  (en : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop)
local notation "before" => retainedNeed 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (extraEnabled (𝕃) en) (H.stopAt far)


open Review.Initial.Access.LowWalls
variable (m : Activation (n+1))
local notation "onCell" => extraEnabled (𝕃) en
local notation "enabled" => enable hc hx C ht (onCell) m
local notation "selected" => pick hc hx C ht (onCell) m
local notation "avg" => ChainWalls.mean 𝕟 C (𝕃) hc ht ht (enabled) (selected) hn2

local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (𝔼) hc ht (𝕣) (enabled)
  (pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht) (selected)
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)


local notation "netPrice" => ChainWalls.signedNet 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (rule) (fees)
local notation "recovered" => Laminar.HeadSite.Access.recover 𝕟 C (𝕃) hc ht
    (T:=K₀) (𝕣) (onCell) (H.stopAt far)


theorem wallSaving_after_restore :
    (gamma:ℝ) * ((∑ r, recovered r) - (∫ z in (0:ℝ)..1, netPrice z)) -
      atSites (𝕃) (H.restorePair far en) ≤ wallSaving hc hx C ht hn2 H far en m := by
  rw [H.restorePair_sum far en hc]
  refine le_trans (le_of_eq ?_) (wallSaving_earned hc hx C ht hn2 H far en m)
  ring

end Reservations.Manuscript
#print axioms Reservations.Manuscript.wallSaving_after_restore
