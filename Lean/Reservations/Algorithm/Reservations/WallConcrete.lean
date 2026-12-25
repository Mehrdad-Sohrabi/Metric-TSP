import Reservations.WallOffer
import Reservations.WallNet
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The actual retention rule of §8, including the activation test for
removed cells. The payment may choose the original table instead. -/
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

def wallSaving := max 0 ((gamma:ℝ)*(before - avg) - atSites (𝕃) (H.lowRefund far en))

theorem wallSaving_nonneg : 0 ≤ wallSaving hc hx C ht hn2 H far en m :=
  le_max_left _ _

theorem wallSaving_valid :
    HeadRebate hc (𝕃) ht C (Initial.Access.extraCharge hc hx C ht H far en (tourOpt c))
      (wallSaving hc hx C ht hn2 H far en m) := by
  unfold wallSaving
  rcases le_total 0 ((gamma:ℝ)*(before - avg) - atSites (𝕃) (H.lowRefund far en)) with h|h
  · rw [max_eq_right h]
    refine changed_retention hc hx C ht hn2 (enabled) (selected) H far en ?_ ?_ ?_
    · rintro K P ⟨R,eq,allowed⟩
      rw [← eq]
      exact allowed.1
    · exact fun _ _ _ _ hp => hp.1.1
    · rw [sub_add_cancel]
  exact .inl (max_eq_left h)

local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (𝔼) hc ht (𝕣) (enabled)
  (pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht) (selected)
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)

/-- This comparison cancels the two root terms and the site-prefix loss.
Only the balance of the wall price, the avoided loss and the switch
correction is new. -/
theorem wallSaving_lower :
    (gamma:ℝ) * (Grid.bill hc (𝔇).u (𝕃).removals (HeadT1.rootOrRestore x (𝕣)) -
      Grid.bill hc (𝔇).u (𝔼).removals (HeadT1.rootOrRestore x (𝕣)) +
      (∑ U ∈ members c ∩ (𝕃).removals, retainedOpening 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣)
        (onCell) (H.stopAt far) U) + attachmentTotal C (𝕃) hc ht (T:=K₀) -
      ChainWalls.switchMean 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) -
      (∫ z in (0:ℝ)..1, ChainWalls.net 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (rule) (fees) z)) -
      atSites (𝕃) (H.lowRefund far en) ≤ wallSaving hc hx C ht hn2 H far en m := by
  refine le_trans ?_ (le_max_right _ _)
  refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ HeadPole.gamma_nn) le_rfl
  have pay := ChainWalls.net_estimate 𝕟 C (𝕃) hc ht ht (𝕣) (rule) (fees) hn2
    (ChainWalls.bill_nn (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected))
  unfold Laminar.HeadSite.Access.retainedNeed ChainWalls.mean
  linarith only [pay]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.wallSaving_valid
#print axioms Reservations.Manuscript.wallSaving_lower
