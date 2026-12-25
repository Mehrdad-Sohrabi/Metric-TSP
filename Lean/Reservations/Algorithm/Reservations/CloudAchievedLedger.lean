import Reservations.CloudGatedLedger
import Reservations.CloudWallBroader
import Reservations.CloudAchievedExit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Retain the actual middle row at the common entropy distribution
and carry its incremental award through the gated integral. -/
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
local notation "F" => fun P : (𝔇).Region => Child.distribution (E (Bands.Region.P P))
local notation "gain" => terminalGain 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (onCell)
  (H.stopAt far) (rule) (fees)


open Exterior.Proposals Exterior.Trees Exterior.Exchange
local notation "CellBill" => finalCell hc hx C ht en m a
local notation "Target" => targetBill hc hx C ht (onCell)
variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)

variable {B : Listing (ProjectionBound.band c x s hs)}
    {rows : (ProjectionBound.band c x s hs).Region → Finset (HeadTripod.Rows C)}
    (joined : BroadListing hc hx C ht (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en) m a B rows)
    (μ : TreeDist n (internal x)) (entropy : IsMaxEntropyLimit μ)
local notation "Reward" => middleScore hc hx C ht (onCell) m a B μ
local notation "Cash" => middleTotal hc hx C ht (onCell) m a B μ

include ok ha joined entropy


local notation "M" => HeadT1.bestSplit 𝕃
local notation "surplusAt" => HeadT1.unspent 𝕃 M

theorem selected_reclaimed_residual (plain : Exterior.PanelChart.Endpoints)
    (mixed : Exterior.MixedChart.Endpoints) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    {find : List (Exterior.Trees.Edge n) → Option (Exterior.Trees.Edge n)}
    (detect : ∀ μ : TreeDist n (internal x), Detects hn μ find)
    {T₁ : Sample n} {i j : RootLabel n}
    (chosen : (𝕃).singleExit T₁ i j ≤ splitMean hx (fitted hn find) (𝕃).singleExit)
    (high : uniform ≤ (𝕃).singleExit T₁ i j) :
    ∃ b : ℝ, 0 ≤ b ∧
      (𝕃).mixedScore M + ((∑ P, offset P) + b)/(extCost:ℝ) + (Column.precision:ℝ)/2 ≤
        3/2-uniform + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x (𝔇).u ∧
      (∑ P, debt P) + surplus - (∑ P : (𝔇).Region, P.price * Bonus P Base) - Cash ≤
        (gamma:ℝ) * ((∫ t in (0:ℝ)..1, gain t) + extra + switch) +
          lowerRemainder hc hx C ht en m a + HeadT1.unspentTotal 𝕃 M + b := by
  choose bonus nn row paid using
    broad_choose_increment hc hx C ht en m a ok ha joined μ entropy plain mixed
  refine ⟨∑ P, bonus P,sum_nonneg (fun P _ => nn P),
    chosen_exterior hc hx C ht (onCell) m a μ entropy hn unit detect chosen high bonus row,?_⟩
  let other := fun P : (𝔇).Region => P.price * Reward P + (surplusAt P + bonus P)
  have covered (P : (𝔇).Region) (hp : P ∈ Middle) :
      debt P ≤ (gamma:ℝ) * pool P + other P := by
    unfold other
    linarith only [paid P hp]
  have nonneg (P : (𝔇).Region) : 0 ≤ other P := by
    have reward := mul_nonneg (show 0 ≤ P.price from ((𝔇).positive P.level).le)
      (reward_nn hc hx C ht (onCell) m a (B:=B) μ P)
    exact add_nonneg reward (add_nonneg (HeadT1.unspent_nonneg 𝕃 M P) (nn P))
  have lower (P : (𝔇).Region) (_ : P ∈ Middle) : -offset P ≤ other P :=
    (neg_nonpos.mpr (fundedAt_nonneg hc hx C ht (onCell) m a P)).trans (nonneg P)
  have ledger := gated_ledger hc hx C ht H far en m a ok ha other covered lower
  have all : (∑ P ∈ Middle, other P) ≤ Cash + (HeadT1.unspentTotal 𝕃 M + ∑ P, bonus P) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun P _ _ => nonneg P)).trans_eq ?_
    simp only [other,middleTotal,HeadT1.unspentTotal,sum_add_distrib]
  unfold lowerRemainder
  linarith only [ledger,all]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.selected_reclaimed_residual
