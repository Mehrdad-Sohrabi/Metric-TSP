import Reservations.WallPurchase
import Reservations.WallTails
import Reservations.ProposalNextJointLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Transfer the §8 table to the physical comparison. A change of pool
must surrender the old low-site refund before claiming a new saving. -/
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
variable (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) →
      (P : (ProjectionBound.band c x s hs).Region) → Fin P.children.card → Fin P.children.card → Prop)
local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (𝔼) hc ht (𝕣) enable
  (pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht) pick
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht enable pick
local notation "avg" => ChainWalls.mean 𝕟 C (𝕃) hc ht ht enable pick hn2
local notation "run" => ChainWalls.running 𝕟 C (𝕃) hc ht ht (𝕣) (rule) (fees)

theorem average_after_restoration {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    (dom : ∀ z ∈ Set.Ioo (0:ℝ) 1, run z ≤ f z) :
    avg ≤ (∫ z in (0:ℝ)..1, f z) - clearedTotal C (𝔼) hc ht (T:=K₀) (𝕣) +
      2 * chargeTotal hc (𝔇).u (roots c (𝕣)) +
      Grid.bill hc (𝔇).u (𝔼).removals (HeadT1.rootOrRestore x (𝕣)) := by
  have price := ChainWalls.mean_bound 𝕟 C (𝕃) hc ht hn2 ht (𝕣) (rule) (fees)
    (ChainWalls.bill_nn (T:=K₀) 𝕟 C (𝕃) hc ht enable pick) hf dom
  have cap := HeadT1.clear_all C (𝔼) hc ht (T:=K₀) (𝕣)
  unfold ChainWalls.mean
  linarith only [price,cap]

variable {Z : SiteRequests (provided (ProjectionBound.band c x s hs) hx)}
  (H : Z.Selection) (far : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ)
  (en : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop)
local notation "before" => retainedNeed 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (extraEnabled (𝕃) en) (H.stopAt far)

theorem changed_retention
    (e1 : ∀ K' (P : (𝔇).Region), enable K' P.P → Grid.excess x P.P ≤ 2)
    (e3 : ∀ K' (P : (𝔇).Region) i j, pick K' P i j → Grid.excess x P.P ≤ 2)
    {r : ℝ} (paid : r + atSites (𝕃) (H.lowRefund far en) ≤ (gamma:ℝ)*(before - avg)) :
    HeadRebate hc (𝕃) ht C (Initial.Access.extraCharge hc hx C ht H far en (tourOpt c)) r := by
  obtain ⟨ε,he,hp⟩ := table_budget
  obtain ⟨tab,buy,price⟩ := ChainWalls.buy 𝕟 C (𝕃) hc ht ht enable pick hn2 e1 e3 he
  refine .inr ⟨tab,buy,?_⟩
  have h := mul_le_mul_of_nonneg_left price HeadPole.gamma_nn
  unfold Initial.Access.extraCharge Initial.Access.retainedCharge siteHeadCharge headAt
  linarith only [h,hp,paid]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.average_after_restoration
#print axioms Reservations.Manuscript.changed_retention
