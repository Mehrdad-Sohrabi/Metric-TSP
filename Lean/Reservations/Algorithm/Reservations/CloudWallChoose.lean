import Reservations.CloudWallAllot
import Reservations.CloudWallShort
import Reservations.CloudWallRepricing
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A local choice of regional row. Throughout the middle interval the only
unseen charges are paid from the pool of permanently absent directions. -/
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

open Exterior.Proposals Exterior.Trees Exterior.Exchange

local notation "Middle" => prunedMiddle hc hx C ht en m a
local notation "Due" => middleDue hc hx C ht (onCell) m a
local notation "Target" => targetBill hc hx C ht (onCell)
local notation "Missing" => missingMiddle hc hx C ht (onCell) m a
local notation "CellBill" => finalCell hc hx C ht en m a

/-- The only remainder after pricing all positive middle rows is the
credit from negative regional balances. -/
def lowerRemainder := -∑ P, max 0 (-debt P)
local notation "unspent" => HeadT1.unspent 𝕃 (HeadT1.bestSplit 𝕃)

theorem lower_nonpos : lowerRemainder hc hx C ht en m a ≤ 0 :=
  neg_nonpos.mpr (sum_nonneg fun _ _ => le_max_left _ _)

theorem lower_negative_credit : lowerRemainder hc hx C ht en m a = -∑ P, max 0 (-debt P) :=
  rfl

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha


variable {B : Listing (ProjectionBound.band c x s hs)}
    {rows : (ProjectionBound.band c x s hs).Region → Finset (HeadTripod.Rows C)}
    (joined : JointListing hc hx C ht (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en) m a B rows)
    (μ : TreeDist n (internal x)) (entropy : IsMaxEntropyLimit μ)
local notation "Reward" => middleScore hc hx C ht (onCell) m a B μ
local notation "Cash" => middleTotal hc hx C ht (onCell) m a B μ
include joined entropy


theorem allocate_middle (mixed : Exterior.MixedChart.Endpoints)
    (P : (𝔇).Region) (hp : P ∈ Middle) :
    ∃ b, certifies hx μ P b ∧ debt P ≤ (gamma:ℝ)*pool P + P.price * Reward P +
      (unspent P + (b - offset P)) := by
  obtain ⟨pos,_,lo,hi,drop⟩ := prunedMiddle_spec hc hx C ht en m a hp
  have weight : 0 ≤ P.price := ((𝔇).positive P.level).le
  have reserve := purse_nn (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected) P
  have valid := positive_balance hc hx C ht (onCell) m a P ok ha pos
  by_cases on : Due P
  case neg =>
    obtain ⟨b,row,bill⟩ := all_idle hc hx C ht (onCell) m a μ mixed entropy P valid pos lo hi drop on
    refine ⟨b,row,?_⟩
    have reward := mul_nonneg weight (reward_nn hc hx C ht (onCell) m a (B:=B) μ P)
    linarith only [bill,mul_nonneg gamma_nn reserve,reward]
  have hr := valid.1.1.1
  have scaled : P.price * (mu:ℝ) ≤ sp P.P := by
    have x₁ := merge_return hc (𝔇) (f:=fun U => if U = univ then 0 else 1)
      (fun _ => by split <;> norm_num) (by simp) P
    have nt : P.P ≠ univ := fun e => hr (e ▸ mem_univ _)
    rwa [ite_eq_right nt,mul_one,mul_one] at x₁

  obtain ⟨b,row,bill⟩ := all_realized hc hx C ht (onCell) m a joined μ mixed entropy P on
  refine ⟨b,row,?_⟩
  rw [add_assoc]
  refine wall_scale (v:=0) (u:=debt P) weight reserve le_rfl scaled ?_
    (absent_allocated hc hx C ht en m a P hr lo)
  linarith only [bill]

theorem choose_increment (plain : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints)
    (P : (𝔇).Region) :
    ∃ b, 0 ≤ b ∧ certifies hx μ P (offset P + b) ∧ (P ∈ Middle →
      debt P ≤ (gamma:ℝ)*pool P + P.price*Reward P + (unspent P + b)) := by
  have old : certifies hx μ P (offset P) :=
    funded_rows hc hx C ht (onCell) m a μ entropy plain mixed P
  have base : certifies hx μ P (offset P + 0) := by rwa [add_zero]
  by_cases hp : P ∈ Middle
  case neg => exact ⟨0,le_rfl,base,fun h => (hp h).elim⟩
  obtain ⟨b,row,bill⟩ := allocate_middle hc hx C ht en m a ok ha joined μ entropy mixed P hp
  rcases le_total b (offset P) with le|le
  · refine ⟨0,le_rfl,base,fun _ => ?_⟩
    linarith only [bill,le]
  refine ⟨b - offset P,sub_nonneg.mpr le,?_,fun _ => ?_⟩
  · rwa [add_sub_cancel]
  exact bill

end Reservations.Manuscript
#print axioms Reservations.Manuscript.lower_nonpos
#print axioms Reservations.Manuscript.choose_increment
