import Reservations.WallResidual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Secure the arrival-price term of every already covered special
wall. Its presence is exactly the common threshold event, since
the cell is always retained and the initial exceptions are ruled
out by a positive excess above that threshold.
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


theorem arrival_rate {e : ℝ} (he : 0 ≤ e) :
    e * Child.distribution e ≤ parentRate e := by
  rcases le_or_gt e (y:ℝ) with hy|hy
  · refine le_trans ?_ (rate_low_enough he hy)
    rw [mul_comm e]
    exact mul_le_mul_of_nonneg_left (by linarith only [he]) (F_nn he)
  refine (mul_le_of_le_one_right he (F_le e)).trans ?_
  rcases lt_or_ge e 0.4 with hl|hl
  · rw [parent_middle hy hl]
    linarith only [he]
  rw [parent_high hl,Child.localRebate]
  split
  · linarith only [min_le_left (0.7115:ℝ) (0.793-0.140*e)]
  next large =>
    have h : max 0 (2-e) ≤ 1 := max_le zero_le_one (by linarith only [large])
    linarith only [h]

theorem secured_rate (P : (𝔇).Region) :
    E P.P * Child.distribution (E P.P) ≤ allowance P := by
  have he := parent_excess_nn P hx
  unfold retainedAllowance
  split
  · let D := actual 𝕟 C (𝕃) hc ht (T:=K₀) (onCell) P
    have ex : 0 ≤ D.extraDebit (HeadTripod.poleFee P) := by
      refine sum_nonneg fun u hu => ?_
      exact le_min (D.b_nn hu) (le_min (by norm_num)
        (add_nonneg (le_max_left _ _) (HeadTripod.poleFee_nn P hx u)))
    rw [mul_comm (E P.P)]
    exact mul_le_mul_of_nonneg_left (by linarith only [he,ex]) (F_nn he)
  exact arrival_rate he

def securedStep (t : ℝ) :=
  ∑ P ∈ good, (onBase) P.P * (if t < 154 * E P.P then 1 else 0)

def securedAverage :=
  ∑ P ∈ good, (onBase) P.P * Child.distribution (E P.P)

def returnedSurplus :=
  ∑ P ∈ good, (offset P + (gamma:ℝ) *
    (sp P.P * (allowance P - E P.P * Child.distribution (E P.P))))

local notation "step" => securedStep hc hx C ht en m a
local notation "price" => securedAverage hc hx C ht en m a
local notation "surplus" => returnedSurplus hc hx C ht en m a

theorem secured_returns_eq :
    securedReturns hc hx C ht en m a = surplus + (gamma:ℝ) * price := by
  unfold securedReturns returnedSurplus securedAverage
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

theorem secured_price_nn {P : (𝔇).Region} (h : P ∈ good) : 0 ≤ sp P.P :=
  ChainWalls.base_nn hc (𝕣) P
    (positive_balance hc hx C ht (onCell) m a P ok ha (mem_filter.mp h).2.1).1.1.1

theorem returnedSurplus_nn : 0 ≤ surplus := by
  refine sum_nonneg fun P hp => add_nonneg (fundedAt_nonneg hc hx C ht (onCell) m a P)
    (mul_nonneg gamma_nn (mul_nonneg ?_ (sub_nonneg.mpr (secured_rate hc hx C ht en P))))
  exact secured_price_nn hc hx C ht en m a ok ha hp

theorem secured_step_mean :
    IntervalIntegrable (step) MeasureTheory.volume 0 1 ∧
      (∫ t in (0:ℝ)..1, step t) ≤ price := by
  have hi (P : (𝔇).Region) (_ : P ∈ good) :=
    (stepFn_integrable (154 * E P.P)).const_mul ((onBase) P.P)
  constructor
  · have h := IntervalIntegrable.sum (good) hi
    unfold securedStep
    convert h using 1
    funext t
    simp [Finset.sum_apply]
  unfold securedStep securedAverage
  rw [intervalIntegral.integral_finsetSum hi]
  refine sum_le_sum fun P h => ?_
  rw [intervalIntegral.integral_const_mul]
  have he := parent_excess_nn P hx
  have t := step_integral_le (154 * E P.P)
  rw [max_eq_right (mul_nonneg (by norm_num) he)] at t
  exact mul_le_mul_of_nonneg_left t
    (mul_nonneg (secured_price_nn hc hx C ht en m a ok ha h) he)

theorem secured_special_iff {P : (𝔇).Region} (h : P ∈ good)
    {t : ℝ} (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
    P.P ∈ walls t ↔ t < 154 * E P.P := by
  have hp := positive_balance hc hx C ht (onCell) m a P ok ha (mem_filter.mp h).2.1
  have hr := hp.1.1.1
  constructor
  · intro wall
    have cut := not_initKeep_lt (mem_specialCells.mp wall).2 hr
    rw [cutSum_splitPoint_lift (𝕣) P.P hr] at cut
    rw [Grid.excess,if_neg (show P.P ≠ univ from fun eq => hr (eq ▸ mem_univ _))]
    exact cut
  intro below
  refine mem_specialCells.mpr ⟨secured_kept hc hx C ht en m a ok ha h ht',fun init => ?_⟩
  have cap := pending_initial hc hx C ht (onCell) m a t P hp ht'.1.le init
  rw [Retention.threshold] at cap
  linarith only [below,cap]

theorem secured_step_eq {t : ℝ} (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
    step t = ∑ D ∈ (carried) ∩ walls t, (onBase) D := by
  have h : (carried) ∩ walls t = (carried).filter fun D => D ∈ walls t := by
    ext D
    simp
  rw [h,sum_filter,sum_image Bands.Region.P_injective.injOn]
  refine sum_congr rfl fun P hp => ?_
  have hwall := secured_special_iff hc hx C ht en m a ok ha hp ht'
  by_cases high : t < 154 * E P.P
  · rw [if_pos high,if_pos (hwall.mpr high),mul_one]
  rw [if_neg high,if_neg (mt hwall.mp high),mul_zero]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.secured_rate
#print axioms Reservations.Manuscript.secured_step_mean
#print axioms Reservations.Manuscript.secured_step_eq
