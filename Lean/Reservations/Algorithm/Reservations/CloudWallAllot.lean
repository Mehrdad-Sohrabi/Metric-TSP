import Reservations.CloudWallResidual
import Reservations.CloudWallRealized
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The middle bid and every low threshold bid share a single proposal list. Collect the actual scores before passing to the physical tour budget. -/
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
def finalCell (P : (𝔇).Region) :=
  min (debt P) (Target P + (if Due P then P.price * (headCoeff * 0.08) else 0) - offset P)

local notation "CellBill" => finalCell hc hx C ht en m a

def finalRemainder :=
  (∑ P ∈ Middle, CellBill P) - ∑ P, max 0 (-debt P)

theorem final_le_pruned : finalRemainder hc hx C ht en m a ≤ prunedRemainder hc hx C ht en m a :=
  sub_le_sub (sum_le_sum fun _ _ => min_le_left _ _) le_rfl

theorem absent_allocated (P : (𝔇).Region) (hr : 𝕣 ∉ P.P) (lo : (Column.y:ℝ) < E P.P) :
    sp P.P * Missing P ≤ pool P := by
  have full : Child.distribution (E P.P) = 1 := by
    rw [Child.distribution,min_eq_left]
    norm_num [Column.y] at lo
    linarith only [lo]
  rw [← one_mul (Missing P),← full]
  unfold missingMiddle
  refine purse_covers (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected) P (onCell) hr _ ?_
  rintro q hq ⟨t,ht',drop,atP⟩
  refine (mem_filter.mp hq).2 (mem_filter.mpr ⟨mem_univ _,t,ht',drop,?_⟩)
  exact mem_filter.mpr ⟨mem_univ _,atP⟩


variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha


theorem final_cell_cap (P : (𝔇).Region) (hp : P ∈ Middle) :
    CellBill P ≤ P.price * (headCoeff * 0.14179) - offset P := by
  obtain ⟨pos,_,lo,hi,t,ht',drop⟩ := prunedMiddle_spec hc hx C ht en m a hp
  have rate := positive_pricedRegion hc hx C ht (onCell) m a P ok ha pos
  obtain ⟨v,w,_,_,_,_,cost,_⟩ := rate.1.2 t ⟨ht'.1.le,ht'.2.le⟩ lo hi drop
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost head_nn)
    (show 0 ≤ P.price from ((𝔇).positive P.level).le)
  have h' := mul_nonneg (show 0 ≤ P.price from ((𝔇).positive P.level).le) head_nn
  refine le_trans (min_le_right _ _) (sub_le_sub ?_ le_rfl)
  unfold targetBill
  split <;> linarith only [h,h']

variable {B : Listing (ProjectionBound.band c x s hs)}
    {rows : (ProjectionBound.band c x s hs).Region → Finset (HeadTripod.Rows C)}
    (joined : JointListing hc hx C ht (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en) m a B rows)
    (μ : TreeDist n (internal x)) (entropy : IsMaxEntropyLimit μ)
local notation "Reward" => middleScore hc hx C ht (onCell) m a B μ
local notation "Cash" => middleTotal hc hx C ht (onCell) m a B μ
include joined entropy

theorem middle_allocated (P : (𝔇).Region) (hp : P ∈ Middle) :
    debt P ≤ (gamma:ℝ) * pool P + P.price * Reward P + CellBill P := by
  obtain ⟨pos,hm,lo,hi,drop⟩ := prunedMiddle_spec hc hx C ht en m a hp
  have weight : 0 ≤ P.price := ((𝔇).positive P.level).le
  have reserve := purse_nn (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected) P
  have cash := mul_nonneg gamma_nn reserve
  have reward := mul_nonneg weight (reward_nn hc hx C ht (onCell) m a (B:=B) μ P)
  unfold finalCell
  rw [add_min]
  refine le_min (le_add_of_nonneg_left (add_nonneg cash reward)) ?_
  by_cases on : Due P
  case neg =>
    rw [ite_eq_right on]
    have h : debt P + offset P ≤ Target P :=
      (le_of_not_gt fun big => on ⟨pos,lo,hi,drop,lt_of_le_of_lt
        (sub_le_self _ (mul_nonneg weight (mul_nonneg head_nn (HeadT1.boost_nn _ _)))) big⟩).trans
        (selected_le_target hc hx C ht (onCell) P
          (positive_balance hc hx C ht (onCell) m a P ok ha pos).1.1.1 hm lo hi)
    linarith only [cash,reward,h]
  rw [ite_eq_left on]
  have hr := (positive_balance hc hx C ht (onCell) m a P ok ha pos).1.1.1
  have scaled : P.price * (mu:ℝ) ≤ sp P.P := by
    have x₁ := merge_return hc (𝔇) (f:=fun U => if U = univ then 0 else 1)
      (fun _ => by split <;> norm_num) (by simp) P
    have nt : P.P ≠ univ := fun e => hr (e ▸ mem_univ _)
    rwa [ite_eq_right nt,mul_one,mul_one] at x₁
  have price₁ := middle_realized_cap hc hx C ht (onCell) m a joined μ entropy P on
  rw [add_assoc]
  refine wall_scale (v:=0) (u:=debt P) weight reserve le_rfl scaled ?_
    (absent_allocated hc hx C ht en m a P hr lo)
  linarith only [price₁]

theorem final_balance (P : (𝔇).Region) :
    debt P + (if P ∈ good then offset P + (gamma:ℝ)*(sp P.P * allowance P) else 0) +
        max 0 (-debt P) ≤
      (gamma:ℝ) * pool P + P.price * Bonus P Base + P.price * Reward P +
        (if P ∈ Middle then CellBill P else 0) := by
  by_cases hp : P ∈ Middle
  · have off := (mem_filter.mp hp).2.1
    have pos := (mem_filter.mp hp).2.2.1
    rw [ite_eq_right off,max_eq_left (neg_nonpos.mpr pos.le),ite_eq_left hp,add_zero,add_zero]
    have bonus := mul_nonneg (show 0 ≤ P.price from ((𝔇).positive P.level).le)
      (thresholdBonus_nonneg hc hx C ht (onCell) m a P Base)
    linarith only [middle_allocated hc hx C ht en m a ok ha joined μ entropy P hp,bonus]
  have paid := pruned_balance hc hx C ht en m a ok ha P
  rw [ite_eq_right hp,add_zero] at paid ⊢
  exact paid.trans (le_add_of_nonneg_right (mul_nonneg ((𝔇).positive P.level).le
    (reward_nn hc hx C ht (onCell) m a (B:=B) μ P)))

theorem final_total :
    (∑ P, debt P) + securedReturns hc hx C ht en m a -
        (∑ P : (𝔇).Region, P.price * Bonus P Base) - Cash ≤
      (gamma:ℝ) * budget + finalRemainder hc hx C ht en m a := by
  have all := sum_le_sum (s:=univ) fun P _ => final_balance hc hx C ht en m a ok ha joined μ entropy P
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← sum_filter,← sum_filter] at all
  have bound := mul_le_mul_of_nonneg_left
    (purse_sum (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)) gamma_nn
  unfold finalRemainder securedReturns middleTotal
  simp only [filter_mem_eq_inter,univ_inter] at all
  linarith only [all,bound]

theorem wall_final_residual :
    (∑ P, debt P) - wallSaving hc hx C ht hn2 H far en (raised) - (gamma:ℝ)*extra -
        (∑ P : (𝔇).Region, P.price * Bonus P Base) - Cash ≤
      finalRemainder hc hx C ht en m a + chainOverhead hc hx C ht H far en m a - surplus := by
  have g := bank_integral (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)
    (onCell) (H.stopAt far)
  have gs := mul_le_mul_of_nonneg_left g gamma_nn
  have cap := (remaining_bases_mean hc hx C ht en m a ok ha).2
  have paid := final_total hc hx C ht en m a ok ha joined μ entropy
  rw [secured_returns_eq] at paid
  have fin := wallSaving_terminal hc hx C ht hn2 H far en (raised)
  unfold chainOverhead
  linarith only [paid,fin,gs,mul_le_mul_of_nonneg_left cap gamma_nn]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.final_le_pruned
#print axioms Reservations.Manuscript.final_cell_cap
#print axioms Reservations.Manuscript.wall_final_residual
