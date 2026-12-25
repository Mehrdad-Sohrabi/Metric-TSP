import Reservations.WallGrouped
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Integrated rebate for any fixed selection of regions. The
remaining rows are paid from the old expected losses, using a
single switch allowance across the selection. -/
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
variable (m a : Piece (n+1) → ℝ)
local notation "onCell" => extraEnabled (𝕃) en
local notation "raised" => Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht (onCell) m a
local notation "enabled" => enable hc hx C ht (onCell) (raised)
local notation "selected" => pick hc hx C ht (onCell) (raised)
local notation "avg" => ChainWalls.mean 𝕟 C (𝕃) hc ht ht (enabled) (selected) hn2

local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (𝔼) hc ht (𝕣) (enabled)
  (pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht) (selected)
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)




local notation "premium" => ChainWalls.switchMean 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣)
local notation "paid" => directCredit 𝕟 C (𝕃) hc ht (T:=K₀) (onCell) (H.stopAt far) (rule)
local notation "charge" => fun t => fees (procKeep x (𝕣) (rule) t) (procWalls x (𝕣) (rule) t)

def wallOverhead :=
  (gamma:ℝ) * (premium + (∫ t in (0:ℝ)..1, (charge) t)) +
    atSites (𝕃) (H.restorePair far en)

theorem wallSaving_grouped (A : Finset (𝔇).Region) {v : ℝ}
    (claim : ∀ t ∈ Set.Ioo (0:ℝ) 1, v ≤ ∑ P ∈ A, (gamma:ℝ) * paid t P) :
    v - wallOverhead hc hx C ht H far en m a ≤
      wallSaving hc hx C ht hn2 H far en (raised) := by
  have inner (t : ℝ) (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
      v / (gamma:ℝ) ≤ ∑ P ∈ A, paid t P := by
    rw [div_le_iff₀ Grid.gamma_pos,mul_comm,mul_sum]
    exact claim t ht'
  have g := grouped_integral 𝕟 C (𝕃) hc ht (T:=K₀) (onCell) (H.stopAt far) (rule) A (fees)
    (ChainWalls.bill_nn (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)) inner
  have gs := mul_le_mul_of_nonneg_left g HeadPole.gamma_nn
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ Grid.gamma_pos.ne'] at gs
  refine le_trans ?_ (wallSaving_terminal hc hx C ht hn2 H far en (raised))
  unfold wallOverhead
  linarith only [gs]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.wallSaving_grouped
