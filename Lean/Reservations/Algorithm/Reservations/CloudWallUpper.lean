import Reservations.CloudWallRealized
import Reservations.CloudWallSchedule
import Reservations.CloudWallRelay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The upper middle interval requires no further per-cell budget.
We obtain a regional row at the same entropy distribution as the bid. -/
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
    {rows : (ProjectionBound.band c x s hs).Region → Finset (HeadTripod.Rows C)} (H : JointListing hc hx C ht en m a B rows)
    (μ : TreeDist n (internal x))
local notation "reward" => middleScore hc hx C ht en m a B μ
local notation "rate" => HeadTripod.Middle.regional


open Laminar.HeadT1
local notation "M" => bestSplit 𝕃
local notation "unusedAt" => unspent 𝕃 M

def certifies (P : (𝔇).Region) (b : ℝ) :=
  (𝕃).regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) μ P.P
      ((𝕃).mixedAward M P + b/(extCost:ℝ))

theorem upper_idle (mixed : Exterior.MixedChart.Endpoints) (hμ : IsMaxEntropyLimit μ)
    (P : (𝔇).Region) (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < debt P)
    (lo : 0.312 ≤ E P.P) (hi : E P.P < 0.4)
    (drop : ∃ t ∈ Set.Ioo (0:ℝ) 1, ¬ Keep t P.P) (off : ¬ wanted P) :
    ∃ b, certifies hx μ P b ∧ debt P + credit P ≤ b + unusedAt P := by
  have hy : (Column.y:ℝ) < E P.P :=
    (by norm_num [Column.y] : (Column.y:ℝ) < 0.312).trans_le lo
  have hr := hp.1.1.1
  have hm := (hp.1.1.2.resolve_left (fun h => hy.not_ge h.1)).1
  have cap : debt P + credit P ≤ P.price * selectedChange 𝕃 P :=
    le_of_not_gt fun big => off ⟨pos,hy,hi,drop,by
      rw [boost_zero 𝕃 P lo,mul_zero,mul_zero,sub_zero];exact big⟩
  obtain ⟨t,_,hd⟩ := drop
  obtain ⟨v,w,vw,_,_,size,_⟩ := live_middle_test hc hx C ht en m a t P hp pos hy hi hd
  let z := unused (P.outer (P.kid v)) + unused (P.outer (P.kid w))
  have small : z ≤ 0.266 := by
    have pay : (D P).topDef v + (D P).topDef w ≤ 0.266 := by
      linarith only [size,lo,incomingOuter_nn (d:=𝔇) hx P.P]
    rw [actual,ite_eq_right hm] at pay
    exact pay
  have ok : eligibleRegion P := ⟨hr,hi.trans (by norm_num)⟩
  obtain ⟨gain,row⟩ := upper_row 𝕃 P μ mixed hμ ok hm lo hi (P.kid_mem v) (P.kid_mem w)
    (fun eq => vw (P.kid_inj eq)) le_rfl small
  refine ⟨_,row,cap.trans ?_⟩
  have hc₀ : 0 ≤ (cStar:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cStar)
  rw [regionalAdd,sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hc₀ (sub_nonneg.mpr gain)))
    ((𝔇).positive P.level).le

include H in
theorem upper_realized (mixed : Exterior.MixedChart.Endpoints) (hμ : IsMaxEntropyLimit μ)
    (P : (𝔇).Region) (on : wanted P) (lo : 0.312 ≤ E P.P) :
    ∃ b, certifies hx μ P b ∧ debt P + credit P ≤ P.price * reward P +
      P.price * (headCoeff * missing P) + b + unusedAt P := by
  have hp := (H.active P).mpr (.inr on)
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
    (joint_cases hc hx C ht en m a H P hp) sdiff_subset left right cost positive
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

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.upper_idle
#print axioms Reservations.Review.Initial.Access.LowWalls.upper_realized
