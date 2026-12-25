import Reservations.CloudWallAncestor
import Reservations.CloudWallExactOffer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Each discarded middle cell with debt above the target price has an admissible proposal in the same variables as the low proposals. Keep its actual poles, inner cut, active rows and two scalar parameters. -/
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

variable (P : (ProjectionBound.band c x s hs).Region)

def targetBill := P.price * (headCoeff * HeadTripod.Cell.targetCost (D P))

local notation "target" => targetBill hc hx C ht en

theorem selected_le_target (hr : 𝕣 ∉ P.P) (hm : P.P ∉ (𝕃).removals)
    (lo : (Column.y:ℝ) < E P.P) (hi : E P.P < 0.4) :
    P.price * selectedChange 𝕃 P ≤ target P := by
  refine mul_le_mul_of_nonneg_left ?_ ((𝔇).positive P.level).le
  rw [selectedChange,actual,ite_eq_right hm]
  linarith only [middle_targets 𝕟 C 𝕃 hc ht (T:=K₀) P,best_middle 𝕃 P hr hm lo hi]

def middleDue : Prop :=
  0 < debt P ∧ (Column.y:ℝ) < E P.P ∧ E P.P < 0.4 ∧
    (∃ t ∈ Set.Ioo (0:ℝ) 1, ¬ Keep t P.P) ∧ 
      P.price * selectedChange 𝕃 P - P.price * (headCoeff * allowBoost 𝕃 P) < debt P + credit P

local notation "wanted" => middleDue hc hx C ht en m a

/-- Common ancestor conditions for a low or middle bid. -/
structure ProposalData (v w : Fin P.children.card) (I : Piece (n+1))
    (S : Finset (HeadTripod.Rows C)) : Prop where
  free : 𝕣 ∉ P.P
  upperExcess : ex x P.P ≤ 0.4
  distinct : v ≠ w
  side : Admissible.Side x P.P 𝕣 I
  original : ∀ A ∈ (𝔇).nodes, Disjoint A P.P → A ⊆ I ∨ A ⊆ (P.P ∪ I)ᶜ
  short : HeadTripod.Witness.shortfall (x:=x) P.P
    (fun A => 2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P S v w A) I
  upper : 𝕦 P S v w ≤ 1/2
  gap : -HeadTripod.Cell.broadRelief (ex x P.P) <
    Small.uncovered x P.P (P.kid v) (P.kid w) (𝕦 P S v w)

open HeadTripod.Middle (regional saving)

structure MiddleBid (v w : Fin P.children.card) (I : Piece (n+1))
    (S : Finset (HeadTripod.Rows C)) : Prop where
  input : ProposalData hc hx C ht P v w I S
  remains : P.P ∉ (𝕃).removals
  columns : (D P).large = {v,w}
  active : ∃ t ∈ Set.Ioo (0:ℝ) 1, ¬ Keep t P.P ∧
    S = (liveCell hc hx C ht en P (Keep t)).live
  earned : ∃ q z : ℝ, 0 ≤ z ∧ z ≤ q ∧ q < 0.287 ∧
    (0.312 ≤ E P.P → q < 0.227) ∧ 0.26 ≤ 𝕦 P S v w ∧
    𝕦 P S v w = 1/2-q+z ∧
    z = Small.reserve x P.P (P.kid v) (P.kid w) + Small.fees x P.P (P.kid v) (P.kid w) ∧
    regional (E P.P) q z ∈ Set.Icc (0:ℝ) 0.08 ∧
    debt P + credit P - P.price * selectedChange 𝕃 P ≤ P.price * (headCoeff * (HeadTripod.Middle.D (E P.P) - q +
      missingMiddle hc hx C ht en m a P - incomingOuter (𝔇) P.P))

theorem Bid.proposalData {v w : Fin P.children.card} {I : Piece (n+1)}
    {S : Finset (HeadTripod.Rows C)} {b : ℝ} (h : Bid hc hx C ht en m a P b v w I S) :
    ProposalData hc hx C ht P v w I S := by
  have eq : ex x P.P = E P.P := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => h.free (e ▸ mem_univ _))]
    rfl
  refine ⟨h.free,eq.le.trans (h.small.trans (by norm_num)),h.distinct,h.side,
    h.original,h.short,h.upper,?_⟩
  have lo : ¬ (0.28299968382075 < ex x P.P ∧ ex x P.P < 0.4) := by
    rw [eq]
    exact fun f => ((by norm_num : (0.24:ℝ) < 0.28299968382075).trans f.1).not_ge h.small
  have lo' : ¬ (0.28299968382075 < ex x P.P ∧ ex x P.P < 0.312) :=
    fun h => lo ⟨h.1,by linarith only [h.2]⟩
  rw [HeadTripod.Cell.broadRelief,HeadTripod.Cell.extraRelief,ite_eq_right lo',
    add_zero,HeadTripod.Cell.relief,ite_eq_right lo,neg_zero]
  exact h.uncovered

theorem middle_bid_exists (ok : Laminar.HeadSite.Access.FinalCredit C (𝕃) m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1) (on : wanted P) :
    ∃ v w I S, MiddleBid hc hx C ht en m a P v w I S := by
  obtain ⟨pos,lo,hi,⟨s₀,hs₀,d₀⟩,big⟩ := on
  obtain ⟨t,ht',drop,seen⟩ := open_visible_max hc hx C ht en m a P hs₀ d₀
  have valid := positive_balance hc hx C ht en m a P ok ha pos
  have hr := valid.1.1.1
  have hm := (valid.1.1.2.resolve_left (fun h => lo.not_ge h.1)).1
  obtain ⟨_,v,w,I,ne,columns,el,adm,short,nn,le,lt,narrow,reg⟩ :=
    selected_offer hc hx C ht en m a P t (positive_balance hc hx C ht en m a P ok ha pos)
      pos lo hi drop big
  have paid := middle_restore hc hx C ht en m a P t seen
    (positive_balance hc hx C ht en m a P ok ha pos) pos lo hi ne columns el.1
  let M := liveCell hc hx C ht en P (Keep t)
  let z := M.target (HeadTripod.poleFee P) v w
  let q := (1+E P.P)/2 - M.lesser v w + z
  have eq : ex x P.P = E P.P := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))]
    rfl
  have wz : z = Small.reserve x P.P (P.kid v) (P.kid w) + Small.fees x P.P (P.kid v) (P.kid w) :=
    actual_target 𝕟 C 𝕃 hc ht en P hr v w
  have widthEq : 𝕦 P M.live v w = M.lesser v w - E P.P/2 := by
    rw [Laminar.HeadSite.Access.width,eq,Laminar.HeadSite.Access.lesser,HeadTripod.Cell.lesser]
    refine congrArg (· - E P.P/2) (sum_congr rfl fun i _ => ?_)
    change less 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P v w i = min ((D P).share i v) ((D P).share i w)
    rw [share_eq hc hx C ht en P,share_eq hc hx C ht en P]
    rfl
  have ew : 𝕦 P M.live v w = 1/2-q+z := by rw [widthEq]; unfold q; ring
  have sizeEq : M.e = E P.P := actual_excess 𝕟 C 𝕃 hc ht en P
  have due : z + 3/2*M.e - (HeadTripod.Cell.relief M.e + allowBoost 𝕃 P) < M.lesser v w := el.2
  rw [sizeEq] at due
  have gap : z + 3/2*(E P.P) - HeadTripod.Cell.broadRelief (E P.P) < M.lesser v w := by
    unfold HeadTripod.Cell.broadRelief
    linarith only [due,boost_upper 𝕃 P]
  have highShare : 0.26 ≤ 𝕦 P M.live v w := by
    by_cases no : allowBoost 𝕃 P = 0
    · have hq : q < 0.227 := narrow no
      change 0 ≤ z at nn
      linarith only [hq,nn,ew]
    have spare : unused (P.outer (P.kid v)) + unused (P.outer (P.kid w)) ≤ z := by
      rw [wz,← actual_target 𝕟 C 𝕃 hc ht (T:=K₀) en P hr v w,actual,ite_eq_right hm,
        HeadTripod.Cell.target]
      exact le_add_of_nonneg_right
        (add_nonneg (HeadTripod.poleFee_nn P hx _) (HeadTripod.poleFee_nn P hx _))
    have hz : z ≤ 0.295 := (show z ≤ q from le).trans ((show q < 0.287 from lt).le.trans (by norm_num))
    have yes := boost_support 𝕃 P ⟨hr,hi.trans (by norm_num)⟩ no (P.kid_mem v)
      (P.kid_mem w) (fun eq => ne (P.kid_inj eq)) spare hz
    linarith only [yes,gap,widthEq,HeadTripod.Cell.broad_relief_lt (E P.P)]
  refine ⟨v,w,I,M.live,⟨hr,eq.le.trans hi.le,ne,adm.1,?_,short,?_,?_⟩,hm,columns,
    ⟨t,ht',drop,rfl⟩,q,z,nn,le,lt,fun h => narrow (boost_zero 𝕃 P h),highShare,ew,wz,reg,paid⟩
  · intro A hA apart
    refine adm.2.2 A ?_ apart
    by_cases top : A = univ
    · exact (mem_ofBands 𝔇 𝕟).mpr (.inr (.inl top))
    exact (mem_ofBands 𝔇 𝕟).mpr (.inl (Bands.node_level hA top))
  · change z ≤ q at le
    linarith only [le,ew]
  rw [Small.uncovered,eq,widthEq,← wz]
  linarith only [gap]

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.middle_bid_exists
