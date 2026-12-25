import Reservations.CloudGatedActive
import Reservations.CloudGatedIntegration
import Reservations.CloudWallResidual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The gate discharges all special-wall bases, including those at
thresholds where a region is retained only intermittently. The middle
payment remains an explicit argument so the result can be reused
for sharper proposal prices. -/
noncomputable section
namespace Reservations.Manuscript
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Laminar.HeadSite Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 4200000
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

open Laminar.ChainWalls.Pruned
local notation "Base" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht
local notation "Keep" => procKeep x (𝕣) (rule)
local notation "pool" => purse (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
local notation "budget" => reserveAll (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
local notation "Bonus" => thresholdBonus hc hx C ht (onCell) m a

local notation "Middle" => prunedMiddle hc hx C ht en m a
local notation "D" => actual (T:=K₀) 𝕟 C 𝕃 hc ht (onCell)
local notation "gain" => terminalGain 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (onCell)
  (H.stopAt far) (rule) (fees)

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)

variable (claim : (ProjectionBound.band c x s hs).Region → ℝ)

def gatedAmount (P : (𝔇).Region) : ℝ :=
  debt P + max 0 (-debt P) +
    (if P ∈ good then offset P + (gamma:ℝ) * (sp P.P * (allowance P - E P.P * Child.distribution (E P.P))) else 0) -
    P.price * Bonus P Base - (if P ∈ Middle then claim P else 0)

local notation "want" => gatedAmount hc hx C ht en m a claim

include ok ha

theorem planned_balance
    (funded : ∀ P ∈ Middle, debt P ≤ (gamma:ℝ) * pool P + claim P)
    (P : (𝔇).Region) : want P ≤ (gamma:ℝ) * pool P := by
  unfold gatedAmount
  by_cases hp : P ∈ Middle
  · have off := (mem_filter.mp hp).2.1
    have pos := (mem_filter.mp hp).2.2.1
    have bonus := mul_nonneg (show 0 ≤ P.price from ((𝔇).positive P.level).le)
      (thresholdBonus_nonneg hc hx C ht (onCell) m a P Base)
    rw [ite_eq_right off,ite_eq_left hp,max_eq_left (neg_nonpos.mpr pos.le)]
    linarith only [funded P hp,bonus]
  have cap := pruned_balance hc hx C ht en m a ok ha P
  rw [ite_eq_right hp] at cap ⊢
  by_cases held : P ∈ good
  · rw [ite_eq_left held] at cap ⊢
    have nn := parent_excess_nn P hx
    have spare := mul_nonneg gamma_nn
      (mul_nonneg (secured_price_nn hc hx C ht en m a ok ha held) (mul_nonneg nn (F_nn nn)))
    linarith only [cap,spare]
  rw [ite_eq_right held] at cap ⊢
  linarith only [cap]

theorem planned_retention
    (lower : ∀ P ∈ Middle, -offset P ≤ claim P)
    (z : ℝ) (P : (𝔇).Region) (hp : P.P ∈ walls z) :
    want P + (gamma:ℝ) * (sp P.P * (E P.P * Child.distribution (E P.P))) ≤
      (gamma:ℝ) * (sp P.P * (Child.distribution (E P.P) * (D P).loss)) := by
  by_cases pos : 0 < debt P
  case neg =>
    have tested := (gated_cases hc hx C ht (onCell) m a P hp).resolve_left pos
    have off : P ∉ good := fun h => pos (mem_filter.mp h).2.1
    have out : P ∉ Middle := fun h => pos (mem_filter.mp h).2.2.1
    have hr := (procWalls_rule x 𝕣
      (HeadTripod.Witness.local_rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
        (enabled) (pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht) (selected)) z hp).1
    have base := ChainWalls.base_nn hc (𝕣) P hr
    have recv := mul_nonneg (show 0 ≤ P.price from ((𝔇).positive P.level).le)
      (thresholdBonus_nonneg hc hx C ht (onCell) m a P Base)
    have enough := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left tested.1 (F_nn (parent_excess_nn P hx))) base) gamma_nn
    rw [gatedAmount,ite_eq_right off,ite_eq_right out,
      max_eq_right (neg_nonneg.mpr (le_of_not_gt pos))]
    linarith only [enough,recv]
  have hr := (positive_balance hc hx C ht (onCell) m a P ok ha pos).1.1.1
  have base := ChainWalls.base_nn hc (𝕣) P hr
  have refund := mul_nonneg base (childReturn_nn 𝕃 P.P)
  have recv := mul_nonneg (show 0 ≤ P.price from ((𝔇).positive P.level).le)
    (thresholdBonus_nonneg hc hx C ht (onCell) m a P Base)
  have bill := region_loss_credit hc hx C ht (onCell) m a P ok ha pos
  unfold gatedAmount
  rw [max_eq_left (neg_nonpos.mpr pos.le)]
  by_cases held : P ∈ good
  · have out : P ∉ Middle := fun h => (mem_filter.mp h).2.1 held
    rw [ite_eq_left held,ite_eq_right out]
    linarith only [bill,refund,recv]
  rw [ite_eq_right held]
  have rate := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (secured_rate hc hx C ht en P) base) gamma_nn
  by_cases mid : P ∈ Middle
  · rw [ite_eq_left mid]
    linarith only [bill,refund,recv,rate,lower P mid]
  rw [ite_eq_right mid]
  linarith only [bill,refund,recv,rate,fundedAt_nonneg hc hx C ht (onCell) m a P]

omit ok ha in
theorem gatedAmount_sum :
    (∑ P, want P) = (∑ P, debt P) + (∑ P, max 0 (-debt P)) + surplus -
      (∑ P : (𝔇).Region, P.price * Bonus P Base) - ∑ P ∈ Middle, claim P := by
  unfold gatedAmount returnedSurplus
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter]

theorem gated_ledger
    (funded : ∀ P ∈ Middle, debt P ≤ (gamma:ℝ) * pool P + claim P)
    (lower : ∀ P ∈ Middle, -offset P ≤ claim P) :
    (∑ P, debt P) + surplus - (∑ P : (𝔇).Region, P.price * Bonus P Base) ≤
      (gamma:ℝ) * ((∫ t in (0:ℝ)..1, gain t) + extra + switch) +
        (∑ P ∈ Middle, claim P) - ∑ P, max 0 (-debt P) := by
  have cap := gated_integral (T:=K₀) 𝕟 C 𝕃 hc ht (enabled) (selected) (onCell) (H.stopAt far) (want)
    (planned_balance hc hx C ht en m a ok ha claim funded)
    (fun z _ P h => planned_retention hc hx C ht en m a ok ha claim lower z P h)
    (fun _ _ P h => gated_active hc hx C ht (onCell) m a P ok ha h)
  rw [gatedAmount_sum] at cap
  linarith only [cap]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.gated_ledger

