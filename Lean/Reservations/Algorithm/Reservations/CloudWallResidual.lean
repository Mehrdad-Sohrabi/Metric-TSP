import Reservations.CloudWallLow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Prune the signed regional sum to the remaining discarded-middle walls. All nonpositive balances are kept. The threshold bonus and the continuation price each occur once. -/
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

def prunedMiddle :=
  (univ : Finset (𝔇).Region).filter fun P =>
    P ∉ good ∧ 0 < debt P ∧ (Column.y:ℝ) < E P.P

local notation "Middle" => prunedMiddle hc hx C ht en m a

def prunedRemainder :=
  (∑ P ∈ Middle, debt P) - ∑ P, max 0 (-debt P)

theorem prunedMiddle_spec {P : (𝔇).Region} (hp : P ∈ Middle) :
    0 < debt P ∧ P.P ∉ (𝕃).removals ∧ (Column.y:ℝ) < E P.P ∧ E P.P < 0.4 ∧
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ¬ Keep t P.P := by
  obtain ⟨_,off,pos,lo⟩ := mem_filter.mp hp
  have no : ¬ (P.P ∈ (𝕃).removals ∨ 0.4 ≤ E P.P ∨ middleHeld hc hx C ht en m a P) :=
    fun h => off (mem_filter.mpr ⟨mem_univ _,pos,h⟩)
  refine ⟨pos,fun h => no (.inl h),lo,lt_of_not_ge (fun h => no (.inr (.inl h))),?_⟩
  by_contra! held
  exact no (.inr (.inr ⟨lo,held⟩))

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

theorem pruned_balance (P : (𝔇).Region) :
    debt P + (if P ∈ good then offset P + (gamma:ℝ)*(sp P.P * allowance P) else 0) +
        max 0 (-debt P) ≤
      (gamma:ℝ) * pool P + P.price * Bonus P Base + (if P ∈ Middle then debt P else 0) := by
  have cash := mul_nonneg gamma_nn (purse_nn (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected) P)
  have bonus := mul_nonneg (show 0 ≤ P.price from ((𝔇).positive P.level).le)
    (thresholdBonus_nonneg hc hx C ht (onCell) m a P Base)
  by_cases paid : P ∈ good
  · have pos := (mem_filter.mp paid).2.1
    have off : P ∉ Middle := fun h => (mem_filter.mp h).2.1 paid
    rw [ite_eq_left paid,max_eq_left (neg_nonpos.mpr pos.le),ite_eq_right off,add_zero,add_zero,← add_assoc]
    exact (held_allocated hc hx C ht en m a P ok ha pos
      (fun _ t => secured_kept hc hx C ht en m a ok ha paid t)).trans (le_add_of_nonneg_right bonus)
  rw [ite_eq_right paid,add_zero]
  rcases le_or_gt (debt P) 0 with nn|pos
  · have off : P ∉ Middle := fun h => (mem_filter.mp h).2.2.1.not_ge nn
    rw [max_eq_right (neg_nonneg.mpr nn),add_neg_cancel,ite_eq_right off,add_zero]
    exact add_nonneg cash bonus
  rw [max_eq_left (neg_nonpos.mpr pos.le),add_zero]
  rcases le_or_gt (E P.P) (Column.y:ℝ) with low|high
  · have off : P ∉ Middle := fun h => (mem_filter.mp h).2.2.2.not_ge low
    rw [ite_eq_right off,add_zero]
    exact low_allocated hc hx C ht en m a P ok ha pos low
  have mid : P ∈ Middle := mem_filter.mpr ⟨mem_univ _,paid,pos,high⟩
  rw [ite_eq_left mid]
  exact le_add_of_nonneg_left (add_nonneg cash bonus)

theorem pruned_total :
    (∑ P, debt P) + securedReturns hc hx C ht en m a -
        (∑ P : (𝔇).Region, P.price * Bonus P Base) ≤
      (gamma:ℝ) * budget + prunedRemainder hc hx C ht en m a := by
  have all := sum_le_sum (s:=univ) fun P _ => pruned_balance hc hx C ht en m a ok ha P
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← sum_filter,← sum_filter] at all
  have bound := mul_le_mul_of_nonneg_left
    (purse_sum (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)) gamma_nn
  unfold prunedRemainder securedReturns
  simp only [filter_mem_eq_inter,univ_inter] at all
  linarith only [all,bound]

theorem wall_pruned_residual :
    (∑ P, debt P) - wallSaving hc hx C ht hn2 H far en (raised) - (gamma:ℝ)*extra -
        (∑ P : (𝔇).Region, P.price * Bonus P Base) ≤
      prunedRemainder hc hx C ht en m a + chainOverhead hc hx C ht H far en m a -
      surplus := by
  have g := bank_integral (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
    (onCell) (H.stopAt far)
  have gs := mul_le_mul_of_nonneg_left g gamma_nn
  have cap := (remaining_bases_mean hc hx C ht en m a ok ha).2
  have paid := pruned_total hc hx C ht en m a ok ha
  rw [secured_returns_eq] at paid
  have final := wallSaving_terminal hc hx C ht hn2 H far en (raised)
  unfold chainOverhead
  linarith only [paid,final,gs,mul_le_mul_of_nonneg_left cap gamma_nn]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.prunedMiddle_spec
#print axioms Reservations.Manuscript.pruned_total
#print axioms Reservations.Manuscript.wall_pruned_residual
