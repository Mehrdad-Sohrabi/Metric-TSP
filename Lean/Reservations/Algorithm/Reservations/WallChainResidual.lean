import Reservations.WallChainIntegral
import Reservations.WallChainRetained
import Reservations.WallSecuredPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
The additional continuation term here is exactly the credit
proved by retained_price_with_walls. After this cancellation,
the bill at a given threshold consists only of the discounted
base at walls outside the secured set.
-/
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


open Review.Initial.Access
local notation "debt" => regionBalance hc hx C ht (onCell) m a
local notation "offset" => fundedAt hc hx C ht (onCell) m a
local notation "allowance" => retainedAllowance hc hx C ht (onCell)
local notation "sp" => arrival hc (Bands.u (𝔇))
open HeadPole
local notation "good" => securedWalls hc hx C ht en m a
local notation "E" => Grid.excess x
local notation "walls" => procWalls x (𝕣) (rule)
local notation "carried" => Finset.image Bands.Region.P (good)
local notation "onBase" => fun D => sp D * E D

local notation "step" => securedStep hc hx C ht en m a
local notation "price" => securedAverage hc hx C ht en m a
local notation "surplus" => returnedSurplus hc hx C ht en m a
local notation "earn" => earnedAt hc hx C ht en m a
local notation "switch" => ChainWalls.switchMean 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣)
local notation "credit" => directCredit 𝕟 C (𝕃) hc ht (T:=K₀) (onCell) (H.stopAt far) (rule)
local notation "flatFee" => ChainWalls.fixedBase (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
local notation "extra" => ChainWalls.paidExtra (T:=K₀) 𝕟 C (𝕃) hc ht (onCell)

def remainingBases (t : ℝ) := flatFee t - step t

local notation "billAt" => remainingBases hc hx C ht en m a

def chainOverhead :=
  (gamma:ℝ) * (switch + (∫ t in (0:ℝ)..1, billAt t)) +
    atSites (𝕃) (H.restorePair far en)

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha


theorem remaining_bases_eq {t : ℝ} (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
    billAt t = (∑ D ∈ walls t \ (carried), (onBase) D) := by
  rw [remainingBases,secured_step_eq hc hx C ht en m a ok ha ht',
    ChainWalls.fixedBase]
  have eq : walls t \ (carried) = walls t \ ((carried) ∩ walls t) := by
    ext D
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq,sum_sdiff_eq_sub inter_subset_right]

theorem remaining_bases_mean :
    IntervalIntegrable (billAt) MeasureTheory.volume 0 1 ∧
    (∫ t in (0:ℝ)..1, flatFee t) ≤ (∫ t in (0:ℝ)..1, billAt t) + price := by
  have hi := ChainWalls.base_integrable (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
  obtain ⟨hit,cap⟩ := secured_step_mean hc hx C ht en m a ok ha
  refine ⟨hi.sub hit,?_⟩
  unfold remainingBases
  rw [intervalIntegral.integral_sub hi hit]
  linarith only [cap]

theorem wallSaving_chain :
    (∑ P ∈ good, earn P) - (gamma:ℝ)*extra - (gamma:ℝ)*price - chainOverhead hc hx C ht H far en m a ≤
      wallSaving hc hx C ht hn2 H far en (raised) := by
  let v := ∑ P ∈ good, earn P
  have inner (t : ℝ) (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
      v / (gamma:ℝ) ≤ ∑ P ∈ good, credit t P := by
    rw [div_le_iff₀ Grid.gamma_pos,mul_comm,mul_sum]
    exact secured_credit hc hx C ht H far en m a ok ha ht'
  have g := ChainWalls.routed_integral (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
    (onCell) (H.stopAt far) (good)
    (fun _ ht' _ hp => secured_kept hc hx C ht en m a ok ha hp ht') inner
  have gs := mul_le_mul_of_nonneg_left g HeadPole.gamma_nn
  rw [mul_sub,mul_sub,mul_sub,mul_div_cancel₀ _ Grid.gamma_pos.ne'] at gs
  have cap := (remaining_bases_mean hc hx C ht en m a ok ha).2
  refine le_trans ?_ (wallSaving_terminal hc hx C ht hn2 H far en (raised))
  unfold chainOverhead
  unfold v at gs
  linarith only [gs,mul_le_mul_of_nonneg_left cap HeadPole.gamma_nn]

theorem wall_chain_residual :
    (∑ P, debt P) - wallSaving hc hx C ht hn2 H far en (raised) - (gamma:ℝ)*extra ≤
      screenedRemainder hc hx C ht en m a + chainOverhead hc hx C ht H far en m a -
      surplus := by
  have eq : (∑ P ∈ good, earn P) = (∑ P ∈ good, debt P) + securedReturns hc hx C ht en m a := by
    unfold securedReturns
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => add_assoc _ _ _
  have paid := wallSaving_chain hc hx C ht hn2 H far en m a ok ha
  rw [eq,secured_returns_eq] at paid
  unfold screenedRemainder
  linarith only [paid,sum_sdiff (f:=(debt)) (subset_univ (good))]


end Reservations.Manuscript
#print axioms Reservations.Manuscript.remaining_bases_eq
#print axioms Reservations.Manuscript.wall_chain_residual
