import Reservations.WallLowRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4500000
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
local notation "𝕗" => portionAt (T:=K₀) C 𝔼 hc ht
local notation "𝕄" => shares C 𝔼 hc ht (T:=K₀) 𝕣
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "E" => Grid.excess x P.P
local notation "G" => edgeGraph (C.tree P)
local notation "J" => site_rowShare 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "F" => Child.distribution E

local notation "𝕀" => enlarged C 𝕃 en m
local notation "Bill" => jointOpenBill hc hx C ht en m a P
local notation "Enabled" => enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)
local notation "Picked" => pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)

variable (other : RetRule (n+1)) (z : ℝ)
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Enabled other Picked
local notation "Keep" => procKeep x 𝕣 Rule z
local notation "Walls" => procWalls x 𝕣 Rule z


local notation "M" => liveCell hc hx C ht en P Keep
local notation "Fees" => HeadTripod.poleFee P
local notation "Cut" => headCoeff * (F * absentSecond hc hx C ht en P Keep)
local notation "𝕦" => Laminar.HeadSite.Access.width 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (HeadTripod.Cell.live M)
local notation "𝕥" => Small.uncovered x P.P
local notation "Flow" => HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (aboveKeep Keep P.P) P
local notation "Live" => flexTotal 𝕟 C 𝕗 𝕣 (aboveKeep Keep P.P) P.P P

/-- The proposal only needs these four inequalities from the live rows.
It can be assigned an ancestor after all proposed cells have been chosen. -/
structure LiveProposal (v w : Fin P.children.card) (I : Piece (n+1)) : Prop where
  free : 𝕣 ∉ P.P
  small : E < 0.093
  distinct : v ≠ w
  admissible : HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I
  short : HeadTripod.Witness.shortfall (x:=x) P.P
    (fun A => 2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (M).live v w A) I
  upper : 𝕦 v w ≤ 1/2
  uncovered : 0 < 𝕥 (P.kid v) (P.kid w) (𝕦 v w)
  charge : Bill - Cut ≤ headCoeff *
    (F * (𝕥 (P.kid v) (P.kid w) (𝕦 v w) + 1.5 * E) - parentRate E)

local notation "Offer" => LiveProposal hc hx C ht en m a P other z
variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (due : 0 < jointOpenBill hc hx C ht en m a P)
    (liveDebt : 0 < regionBalance hc hx C ht en m a P)
include ok ha due liveDebt

theorem live_proposal (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P) (big : Cut < Bill) :
    ∃ v w I, Offer v w I := by
  obtain ⟨hr,yes⟩ := gate hc hx C ht en m a P ok ha due liveDebt he
  have no := live_no_split hc hx C ht en m a P other z ok ha due liveDebt he hd
  have bound := live_bill hc hx C ht en m a P other z ok ha due liveDebt he hd
  have pos := pos_of_mul_pos_right ((sub_pos.mpr big).trans_le bound) head_nn
  have eq : (M).e = E := actual_excess 𝕟 C 𝕃 hc ht en P
  have exE : ex x P.P = E := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun h => hr (h ▸ mem_univ _))]
    rfl
  have hp : 0 < (M).lowNeed Fees := by
    rw [HeadTripod.Cell.lowNeed,eq]
    exact pos.trans_le (le_max_right _ _)
  have nn := (parent_excess_nn P hx).trans eq.ge
  have small := ((M).gap_pair (HeadTripod.child_connected C P) no
    (fun v _ => HeadTripod.poleFee_nn P hx v) nn (eq.le.trans he) hp).1
  have gap := (M).gap_positive nn (eq.le.trans he) hp
  obtain ⟨v,w,ne,poles,le,price⟩ := (M).positive_remainder (HeadTripod.child_connected C P) no
    (fun v _ => HeadTripod.poleFee_nn P hx v) nn (small.le.trans (by norm_num))
    (by linarith only [gap])
  have large : (M).large = {v,w} := by rw [poles]; ext; simp
  rw [eq] at small gap le
  obtain ⟨q,adj,path⟩ := HeadTripod.first_edge ((HeadTripod.child_connected C P) v w) ne
  have hv := (M).large_sub (show v ∈ (M).large by simp [large])
  have hw := (M).large_sub (show w ∈ (M).large by simp [large])
  have lo := ((M).lesser_le ne hv hw (a:=v) (b:=q) (.refl _) path).trans
    (live_split hc hx C ht en P Keep v q)
  have nn' : 0 ≤ (M).target Fees v w := add_nonneg
    (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (HeadTripod.poleFee_nn P hx v) (HeadTripod.poleFee_nn P hx w))
  have low : E ≤ Live v q := by
    linarith only [lo,price,gap,nn',parent_excess_nn P hx]
  have ex : ∃ I, HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
      HeadTripod.Witness.shortfall (x:=x) P.P (Flow v q) I := by
    by_contra none
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))] at low
    obtain ⟨edge,nq⟩ := edgeGraph_adj.mp adj
    have failed := HeadTripod.Witness.failure (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 P Enabled other Picked z hr hd
    exact failed (.inr (.inr ⟨⟨P,rfl,v,q,edge,nq⟩,⟨yes,none,.inl (.inr small),w,ne,large,path⟩,
      allCuts_pass hc hx C ht P Keep none low⟩))
  obtain ⟨I,adm,short⟩ := ex
  have widthEq : 𝕦 v w = (M).lesser v w - E/2 := by
    rw [Laminar.HeadSite.Access.width,exE,Laminar.HeadSite.Access.lesser,HeadTripod.Cell.lesser]
    refine congrArg (· - E/2) (sum_congr rfl fun i _ => ?_)
    change less 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P v w i = min ((D).share i v) ((D).share i w)
    rw [share_eq hc hx C ht en P,share_eq hc hx C ht en P]
    rfl
  have uncoveredEq : 𝕥 (P.kid v) (P.kid w) (𝕦 v w) =
      (M).lesser v w - (M).target Fees v w - 1.5*E := by
    rw [Small.uncovered,widthEq,exE,← actual_target 𝕟 C 𝕃 hc ht en P hr]
    change (M).lesser v w - E/2 - (D).target Fees v w - E =
      (M).lesser v w - (D).target Fees v w - 1.5 * E
    ring
  refine ⟨v,w,I,hr,small,ne,adm,?_,?_,?_,?_⟩
  · have limit := live_amount hc hx C ht en P Keep ne large path
    rcases short with left|right
    · exact .inl ((limit _).trans_lt left)
    exact .inr ((limit _).trans_lt right)
  · linarith only [widthEq,le]
  · linarith only [uncoveredEq,price,gap]
  exact bound.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (by linarith only [uncoveredEq,price])
      (F_nn (parent_excess_nn P hx))) le_rfl) head_nn)

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.live_proposal
