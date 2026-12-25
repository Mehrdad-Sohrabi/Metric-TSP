import Reservations.CloudWallBroad
import Reservations.CloudWallChoose
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Price middle cells on the full machine-generated listing. -/
noncomputable section
namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge 𝔇 hx
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)

local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "Old" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "δ" => gross_perRegion hc hx C ht en (𝕀) (𝕓)
local notation "Gross" => gross_openBill hc hx C ht en m a

local notation "Base" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "Keep" => procKeep x 𝕣 Policy
local notation "Bonus" => fun P => thresholdBonus hc hx C ht en m a P Base
local notation "debt" => regionBalance hc hx C ht en m a
local notation "credit" => fundedAt hc hx C ht en m a
local notation "claimAt" => fun P => δ P - (Gross P - (Bonus) P)
local notation "E" => Grid.excess x
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en
local notation "𝕦" => Laminar.HeadSite.Access.width 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣
local notation "covered" => thresholdBonus_earns hc hx C ht en m a

local notation "wanted" => middleDue hc hx C ht en m a
local notation "request" => Bid hc hx C ht en m a
local notation "middle" => MiddleBid hc hx C ht en m a
local notation "dataAt" => ProposalData hc hx C ht
local notation "oldLow" => fun P => P ∈ Listing.regions (Old) ∨ 0 < (Bonus) P
local notation "rowData" => Bands.Region (𝔇) → Finset (HeadTripod.Rows C)

local notation "target" => targetBill hc hx C ht en
local notation "missing" => missingMiddle hc hx C ht en m a
variable {B : Listing (ProjectionBound.band c x s hs)}
    {rows : (ProjectionBound.band c x s hs).Region → Finset (HeadTripod.Rows C)} (H : BroadListing hc hx C ht en m a B rows)
    (μ : TreeDist n (internal x))
local notation "reward" => middleScore hc hx C ht en m a B μ
local notation "rate" => HeadTripod.Middle.regional


open Laminar.HeadT1
local notation "M" => bestSplit 𝕃
local notation "unusedAt" => unspent 𝕃 M


open Reservations.Exterior.Controls.Region (narrowGain target_bounds basic_nn)

include H in
theorem broad_upper_realized (mixed : Exterior.MixedChart.Endpoints) (hμ : IsMaxEntropyLimit μ)
    (P : (𝔇).Region) (on : wanted P) (lo : 0.312 ≤ E P.P) :
    ∃ b, certifies hx μ P b ∧ debt P + credit P ≤ P.price * reward P +
      P.price * (headCoeff * missing P) + b + unusedAt P := by
  have hp := H.active P (.inr on)
  have h := H.middleBid P on
  obtain ⟨q,z,hz,zle,_,narrow,_,mass,price,reg,paid⟩ := h.earned
  have ht' := narrow lo
  have eq : ex x P.P = E P.P := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => h.input.free (e ▸ mem_univ _))]
    rfl
  have cut : Small.Mid.Domain x 𝕣 P.P (B.inner P) (B.first P) (B.second P) :=
    ⟨h.input.free,h.input.side,h.input.upperExcess,
      (P.mem_children.mp (P.kid_mem _)).2,(P.mem_children.mp (P.kid_mem _)).2,
      (P.mem_children.mp (P.kid_mem _)).1.nonempty,(P.mem_children.mp (P.kid_mem _)).1.nonempty,
      HeadTripod.child_separation P _ _ h.input.distinct⟩

  have hi := on.2.2.1
  have ok : eligibleRegion P := ⟨h.input.free,hi.trans (by norm_num)⟩
  have reserve : unused (P.outer (B.first P)) + unused (P.outer (B.second P)) ≤ z := by
    rw [price,Listing.first,Listing.second,← actual_target 𝕟 C 𝕃 hc ht (T:=K₀) en P h.input.free (B.left P) (B.right P),
      actual,ite_eq_right h.remains,HeadTripod.Cell.target]
    exact le_add_of_nonneg_right
      (add_nonneg (HeadTripod.poleFee_nn P hx _) (HeadTripod.poleFee_nn P hx _))
  have mv : B.first P ∈ P.children := P.kid_mem _
  have mw : B.second P ∈ P.children := P.kid_mem _
  have ne : B.first P ≠ B.second P := fun eq => h.input.distinct (P.kid_inj eq)
  have zu : z ≤ 0.266 := by linarith only [zle,ht']
  have row := (upper_row 𝕃 P μ mixed hμ ok h.remains lo hi mv mw ne reserve zu).2
  refine ⟨_,row,?_⟩
  obtain ⟨cost,positive⟩ := two_pole_targets 𝕃 P ok hi.le mv mw ne reserve zu
  let W := remainingShore P (B.first P) (B.second P)
  have left : Disjoint W (B.first P) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_union_left _ hb)
  have right : Disjoint W (B.second P) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_union_right _ hb)
  rw [← eq] at lo positive
  have earn := Small.Mid.upper_middle_payment hx μ hμ cut lo mass price hz zle ht'.le
    (broad_cases hc hx C ht en m a H P hp) sdiff_subset left right cost positive
  rw [eq] at earn
  have leak : pairSum x P.P (B.inner P \ B.parent P) ≤ incomingOuter (𝔇) P.P := by
    obtain ⟨R,hR⟩ := parent_region P hc h.input.free
    rw [incomingOuter_eq hR]
    exact B.outside_le P R hx hR

  have cash := mul_le_mul_of_nonneg_left earn (show 0 ≤ P.price from ((𝔇).positive P.level).le)
  have used := mul_le_mul_of_nonneg_left leak (mul_nonneg
    (show 0 ≤ P.price from ((𝔇).positive P.level).le) head_nn)
  rw [middleScore,ite_eq_left on,regionalAdd,upperGain]
  unfold Exterior.Proposals.score
  unfold Listing.parent at cash used
  simp only [remainingShore] at cash ⊢
  linarith only [cash,used,paid]

include H in
theorem broad_lower_realized (mixed : Exterior.MixedChart.Endpoints) (hμ : IsMaxEntropyLimit μ)
    (P : (𝔇).Region) (on : wanted P) (high : E P.P < 0.312) :
    ∃ b, certifies hx μ P b ∧ debt P + credit P ≤ P.price * reward P +
      P.price * (headCoeff * missing P) + b + unusedAt P := by
  have hp := H.active P (.inr on)
  have h := H.middleBid P on
  obtain ⟨q,z,hz,zle,ht',_,share,mass,price,reg,paid⟩ := h.earned
  have eq : ex x P.P = E P.P := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => h.input.free (e ▸ mem_univ _))]
    rfl
  have cut : Small.Mid.Domain x 𝕣 P.P (B.inner P) (B.first P) (B.second P) :=
    ⟨h.input.free,h.input.side,h.input.upperExcess,
      (P.mem_children.mp (P.kid_mem _)).2,(P.mem_children.mp (P.kid_mem _)).2,
      (P.mem_children.mp (P.kid_mem _)).1.nonempty,(P.mem_children.mp (P.kid_mem _)).1.nonempty,
      HeadTripod.child_separation P _ _ h.input.distinct⟩

  have hi := on.2.2.1
  have ok : eligibleRegion P := ⟨h.input.free,hi.trans (by norm_num)⟩
  have reserve : unused (P.outer (B.first P)) + unused (P.outer (B.second P)) ≤ z := by
    rw [price,Listing.first,Listing.second,← actual_target 𝕟 C 𝕃 hc ht (T:=K₀) en P h.input.free (B.left P) (B.right P),
      actual,ite_eq_right h.remains,HeadTripod.Cell.target]
    exact le_add_of_nonneg_right
      (add_nonneg (HeadTripod.poleFee_nn P hx _) (HeadTripod.poleFee_nn P hx _))
  have mv : B.first P ∈ P.children := P.kid_mem _
  have mw : B.second P ∈ P.children := P.kid_mem _
  have ne : B.first P ≠ B.second P := fun eq => h.input.distinct (P.kid_inj eq)

  have zu : z ≤ 0.295 := by linarith only [zle,ht']
  obtain ⟨a₀,yes,row⟩ := narrow_row 𝕃 P μ mixed hμ ok h.remains on.2.1 high.le mv mw ne reserve zu
  refine ⟨_,row,?_⟩
  let W := remainingShore P (B.first P) (B.second P)
  have left : Disjoint W (B.first P) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_union_left _ hb)
  have right : Disjoint W (B.second P) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_union_right _ hb)

  have lo : 0.282999 ≤ ex x P.P := by
    have l := on.2.1
    norm_num [Column.y] at l
    linarith only [eq,l]
  rw [← eq] at high yes
  have earn := Small.Mid.narrow_middle_payment hx μ hμ cut lo high.le mass price hz zle ht'.le share
    (broad_cases hc hx C ht en m a H P hp) sdiff_subset left right yes
  rw [eq] at earn
  have leak : pairSum x P.P (B.inner P \ B.parent P) ≤ incomingOuter (𝔇) P.P := by
    obtain ⟨R,hR⟩ := parent_region P hc h.input.free
    rw [incomingOuter_eq hR]
    exact B.outside_le P R hx hR

  have cash := mul_le_mul_of_nonneg_left earn (show 0 ≤ P.price from ((𝔇).positive P.level).le)
  have used := mul_le_mul_of_nonneg_left leak (mul_nonneg
    (show 0 ≤ P.price from ((𝔇).positive P.level).le) head_nn)
  rw [middleScore,ite_eq_left on,regionalAdd,add_sub_cancel_right]
  unfold Exterior.Proposals.score
  unfold Listing.parent at cash used
  simp only [remainingShore] at cash ⊢
  linarith only [cash,used,paid]


include H in
theorem broad_all_realized (mixed : Exterior.MixedChart.Endpoints) (hμ : IsMaxEntropyLimit μ)
    (P : (𝔇).Region) (on : wanted P) :
    ∃ b, certifies hx μ P b ∧ debt P + credit P ≤ P.price * reward P +
      P.price * (headCoeff * missing P) + b + unusedAt P := by
  rcases lt_or_ge (E P.P) 0.312 with h|h
  · exact broad_lower_realized hc hx C ht en m a H μ mixed hμ P on h
  exact broad_upper_realized hc hx C ht en m a H μ mixed hμ P on h

end Reservations.Review.Initial.Access.LowWalls

#print axioms Reservations.Review.Initial.Access.LowWalls.broad_all_realized
end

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

local notation "unspent" => HeadT1.unspent 𝕃 (HeadT1.bestSplit 𝕃)

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha


variable {B : Listing (ProjectionBound.band c x s hs)}
    {rows : (ProjectionBound.band c x s hs).Region → Finset (HeadTripod.Rows C)}
    (joined : BroadListing hc hx C ht (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en) m a B rows)
    (μ : TreeDist n (internal x)) (entropy : IsMaxEntropyLimit μ)
local notation "Reward" => middleScore hc hx C ht (onCell) m a B μ
local notation "Cash" => middleTotal hc hx C ht (onCell) m a B μ
include joined entropy


theorem broad_allocate_middle (mixed : Exterior.MixedChart.Endpoints)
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

  obtain ⟨b,row,bill⟩ := broad_all_realized hc hx C ht (onCell) m a joined μ mixed entropy P on
  refine ⟨b,row,?_⟩
  rw [add_assoc]
  refine wall_scale (v:=0) (u:=debt P) weight reserve le_rfl scaled ?_
    (absent_allocated hc hx C ht en m a P hr lo)
  linarith only [bill]

theorem broad_choose_increment (plain : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints)
    (P : (𝔇).Region) :
    ∃ b, 0 ≤ b ∧ certifies hx μ P (offset P + b) ∧ (P ∈ Middle →
      debt P ≤ (gamma:ℝ)*pool P + P.price*Reward P + (unspent P + b)) := by
  have old : certifies hx μ P (offset P) :=
    funded_rows hc hx C ht (onCell) m a μ entropy plain mixed P
  have base : certifies hx μ P (offset P + 0) := by rwa [add_zero]
  by_cases hp : P ∈ Middle
  case neg => exact ⟨0,le_rfl,base,fun h => (hp h).elim⟩
  obtain ⟨b,row,bill⟩ := broad_allocate_middle hc hx C ht en m a ok ha joined μ entropy mixed P hp
  rcases le_total b (offset P) with le|le
  · refine ⟨0,le_rfl,base,fun _ => ?_⟩
    linarith only [bill,le]
  refine ⟨b - offset P,sub_nonneg.mpr le,?_,fun _ => ?_⟩
  · rwa [add_sub_cancel]
  exact bill

end Reservations.Manuscript
#print axioms Reservations.Manuscript.broad_choose_increment
