import Reservations.WallPremiumRows
import Reservations.WallSecuredPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The outstanding wall price consists solely of the base
at unsecured walls, the first-switch allowance, premiums on
the schedule's continuing nonremoved rows and restoration. -/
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
local notation "refBill" => ChainWalls.referenceBill (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
local notation "rows" => ChainWalls.premiumRows (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
local notation "rowFee" => ChainWalls.referencePremium (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
local notation "switch" => ChainWalls.switchMean 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣)
local notation "credit" => directCredit 𝕟 C (𝕃) hc ht (T:=K₀) (onCell) (H.stopAt far) (rule)

def outstandingBill (t : ℝ) := refBill t - step t

local notation "billAt" => outstandingBill hc hx C ht en m a

def outstandingOverhead :=
  (gamma:ℝ) * (switch + (∫ t in (0:ℝ)..1, billAt t)) +
    atSites (𝕃) (H.restorePair far en)

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha


theorem outstanding_bill_eq {t : ℝ} (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
    billAt t = (∑ D ∈ walls t \ (carried), (onBase) D) + ∑ r ∈ rows t, rowFee t r := by
  rw [outstandingBill,secured_step_eq hc hx C ht en m a ok ha ht',
    ChainWalls.referenceBill,ChainWalls.fixedBase,
    ChainWalls.premium_sum (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected) t]
  have eq : walls t \ (carried) = walls t \ ((carried) ∩ walls t) := by
    ext D
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq,sum_sdiff_eq_sub inter_subset_right]
  ring

theorem outstanding_bill_mean :
    IntervalIntegrable (billAt) MeasureTheory.volume 0 1 ∧
    (∫ t in (0:ℝ)..1, refBill t) ≤ (∫ t in (0:ℝ)..1, billAt t) + price := by
  have hi := ChainWalls.reference_integrable (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
  obtain ⟨hit,cap⟩ := secured_step_mean hc hx C ht en m a ok ha
  refine ⟨hi.sub hit,?_⟩
  unfold outstandingBill
  rw [intervalIntegral.integral_sub hi hit]
  linarith only [cap]

theorem wallSaving_premium :
    (∑ P ∈ good, earn P) - (gamma:ℝ)*price - outstandingOverhead hc hx C ht H far en m a ≤
      wallSaving hc hx C ht hn2 H far en (raised) := by
  let v := ∑ P ∈ good, earn P
  have inner (t : ℝ) (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
      v / (gamma:ℝ) ≤ ∑ P ∈ good, credit t P := by
    rw [div_le_iff₀ Grid.gamma_pos,mul_comm,mul_sum]
    exact secured_credit hc hx C ht H far en m a ok ha ht'
  have g := ChainWalls.premium_integral (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
    (onCell) (H.stopAt far) (good)
    (fun _ ht' _ hp => secured_kept hc hx C ht en m a ok ha hp ht') inner
  have gs := mul_le_mul_of_nonneg_left g HeadPole.gamma_nn
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ Grid.gamma_pos.ne'] at gs
  have cap := (outstanding_bill_mean hc hx C ht en m a ok ha).2
  refine le_trans ?_ (wallSaving_terminal hc hx C ht hn2 H far en (raised))
  unfold outstandingOverhead
  unfold v at gs
  linarith only [gs,mul_le_mul_of_nonneg_left cap HeadPole.gamma_nn]

theorem wall_premium_residual :
    (∑ P, debt P) - wallSaving hc hx C ht hn2 H far en (raised) ≤
      screenedRemainder hc hx C ht en m a + outstandingOverhead hc hx C ht H far en m a -
      surplus := by
  have eq : (∑ P ∈ good, earn P) = (∑ P ∈ good, debt P) + securedReturns hc hx C ht en m a := by
    unfold securedReturns
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => add_assoc _ _ _
  have paid := wallSaving_premium hc hx C ht hn2 H far en m a ok ha
  rw [eq,secured_returns_eq] at paid
  unfold screenedRemainder
  linarith only [paid,sum_sdiff (f:=(debt)) (subset_univ (good))]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.outstanding_bill_eq
#print axioms Reservations.Manuscript.wall_premium_residual
