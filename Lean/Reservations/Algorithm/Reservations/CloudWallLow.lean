import Reservations.CloudWallRegion
import Reservations.WallChainResidual
import Reservations.WallLowSettlement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Price a discarded low region at the best threshold plus the allocation of never-exposed directions. Held regions retain their full allowance. -/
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

variable (P : (ProjectionBound.band c x s hs).Region)
local notation "Ever" => sometimesActive hc hx C ht (onCell) m a P Base
local notation "Missing" => neverSecond hc hx C ht (onCell) m a P Base
local notation "F" => Child.distribution (E P.P)
local notation "D" => actual 𝕟 C (𝕃) hc ht (T:=K₀) (onCell) P

theorem missing_allocated (hr : 𝕣 ∉ P.P) : sp P.P * (F * Missing) ≤ pool P := by
  unfold neverSecond
  refine purse_covers (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected) P (onCell) hr _ ?_
  rintro q hq ⟨t,_,drop,atP⟩
  refine (mem_filter.mp hq).2 (mem_filter.mpr ⟨mem_univ _,t,drop,?_⟩)
  exact mem_filter.mpr ⟨mem_univ _,atP⟩

theorem wall_scale {u v p b q g l : ℝ}
    (hp : 0 ≤ p) (h : 0 ≤ g)
    (credit₀ : 0 ≤ v) (scaled : p * (mu:ℝ) ≤ q)
    (amount : u + v - b ≤ p * (headCoeff * l)) (allocated : q * l ≤ g) :
    u ≤ (gamma:ℝ) * g + b := by
  by_cases paid : u ≤ b
  · exact paid.trans (le_add_of_nonneg_left (mul_nonneg gamma_nn h))
  have pos : 0 < p * (headCoeff * l) := by linarith only [amount,credit₀,paid]
  have nn := (pos_of_mul_pos_right (pos_of_mul_pos_right pos hp) head_nn).le
  have cap := mul_le_mul_of_nonneg_right scaled (mul_nonneg gamma_nn nn)
  unfold headCoeff at amount
  linarith only [amount,credit₀,cap,mul_le_mul_of_nonneg_left allocated gamma_nn]

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

theorem low_dropped_allocated (pos : 0 < debt P) (low : E P.P ≤ (Column.y:ℝ))
    {t : ℝ} (drop : ¬ Keep t P.P) :
    debt P ≤ (gamma:ℝ) * pool P + P.price * Bonus P Base := by
  have hr := (positive_balance hc hx C ht (onCell) m a P ok ha pos).1.1.1
  have due := ((positive_settledRegion hc hx C ht (onCell) m a P ok ha pos).2 low t drop).2.1
  have scaled : P.price * (mu:ℝ) ≤ sp P.P := by
    have x₁ := merge_return hc (𝔇) (f:=fun U => if U = univ then 0 else 1)
      (fun _ => by split <;> norm_num) (by simp) P
    have nt : P.P ≠ univ := fun e => hr (e ▸ mem_univ _)
    rwa [ite_eq_right nt,mul_one,mul_one] at x₁
  exact wall_scale ((𝔇).positive P.level).le
    (purse_nn (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected) P)
    (fundedAt_nonneg hc hx C ht (onCell) m a P) scaled due
    (missing_allocated hc hx C ht en m a P hr)

theorem held_allocated (pos : 0 < debt P)
    (held : ∀ t ∈ Set.Ioo (0:ℝ) 1, Keep t P.P) : earn P ≤ (gamma:ℝ) * pool P := by
  have hr := (positive_balance hc hx C ht (onCell) m a P ok ha pos).1.1.1
  have paid := purse_held (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected) P (onCell) hr held
  have refund := mul_nonneg (ChainWalls.base_nn hc (𝕣) P hr) (childReturn_nn (𝕃) P.P)
  unfold earnedAt
  linarith only [region_loss_credit hc hx C ht (onCell) m a P ok ha pos,refund,
    mul_le_mul_of_nonneg_left paid gamma_nn]

theorem low_allocated (pos : 0 < debt P) (low : E P.P ≤ (Column.y:ℝ)) :
    debt P ≤ (gamma:ℝ) * pool P + P.price * Bonus P Base := by
  by_cases held : ∀ t ∈ Set.Ioo (0:ℝ) 1, Keep t P.P
  · have full := held_allocated hc hx C ht en m a P ok ha pos held
    have hr := (positive_balance hc hx C ht (onCell) m a P ok ha pos).1.1.1
    have nn := parent_excess_nn P hx
    have rate := (mul_nonneg nn (F_nn nn)).trans (secured_rate hc hx C ht en P)
    have saved := mul_nonneg gamma_nn (mul_nonneg (ChainWalls.base_nn hc (𝕣) P hr) rate)
    have bonus := mul_nonneg (show 0 ≤ P.price from ((𝔇).positive P.level).le)
      (thresholdBonus_nonneg hc hx C ht (onCell) m a P Base)
    unfold earnedAt at full
    linarith only [full,bonus,saved,fundedAt_nonneg hc hx C ht (onCell) m a P]
  push Not at held
  obtain ⟨t,_,drop⟩ := held
  exact low_dropped_allocated hc hx C ht en m a P ok ha pos low drop

end Reservations.Manuscript
#print axioms Reservations.Manuscript.missing_allocated
#print axioms Reservations.Manuscript.held_allocated
#print axioms Reservations.Manuscript.low_allocated
