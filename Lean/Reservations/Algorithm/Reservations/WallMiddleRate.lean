import Reservations.WallMiddleLoss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, two live poles above y. Charge only the part exceeding the
additional target payments to the proposal and regional estimates. -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical
variable {ι V : Type*} (M : Cell ι V) {G : SimpleGraph V}

theorem middle_rate (hc : G.Preconnected) (hs : M.NoSplit G)
    {v w : V} (vw : v ≠ w) (h : M.large = {v,w})
    (j : V → ℝ) (hj : ∀ i ∈ M.rem, 0 ≤ j i)
    (lo : 0.28299968382075 < M.e) (hi : M.e < 0.4)
    (gap : allowance M.e < M.loss - M.extraDebit j) :
    M.Eligible j v w ∧ 0 ≤ M.target j v w ∧
      M.target j v w ≤ (1+M.e)/2 - M.lesser v w + M.target j v w ∧
      (1+M.e)/2 - M.lesser v w + M.target j v w < 0.227 ∧
      M.loss - M.extraDebit j ≤ M.lesser v w - M.target j v w := by
  have hv := M.large_sub (show v ∈ M.large by simp [h])
  have hw := M.large_sub (show w ∈ M.large by simp [h])
  have cap := M.lesser_le_excess hc hs vw hv hw
  have eligible := M.eligible_of_gap hc hs (by linarith only [lo]) vw h j hj (by
    rw [relief,ite_eq_left ⟨lo,hi⟩]
    unfold allowance at gap
    linarith only [gap])
  have small := eligible.1
  have av : 0 ≤ M.topDef v + j v := add_nonneg (le_max_left _ _) (hj _ hv)
  have aw : 0 ≤ M.topDef w + j w := add_nonneg (le_max_left _ _) (hj _ hw)
  refine ⟨eligible,?_,by linarith only [cap],?_,?_⟩
  · unfold target
    linarith only [av,aw]
  · have fee := eligible.2
    rw [relief,ite_eq_left ⟨lo,hi⟩] at fee
    linarith only [fee,lo]
  unfold target at small ⊢
  rw [M.two_extra vw h j hj,min_eq_right (by linarith only [small,aw]),
    min_eq_right (by linarith only [small,av])]
  linarith only [M.away_poles vw hv hw]

end Reservations.Laminar.HeadTripod.Cell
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
variable (z : ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "Base" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "Keep" => procKeep x 𝕣 Policy z
local notation "M" => liveCell hc hx C ht en P Keep
local notation "Fees" => HeadTripod.poleFee P
local notation "debt" => regionBalance hc hx C ht en m a P
local notation "credit" => fundedAt hc hx C ht en m a P
local notation "charge" => P.price * (headCoeff * HeadTripod.Cell.targetCost (D))
local notation "t₁" => fun v w => (1+E)/2 - HeadTripod.Cell.lesser (M) v w +
  HeadTripod.Cell.target (M) Fees v w

def middleOffer : Prop :=
  ∃ v w I, v ≠ w ∧ (D).large = {v,w} ∧ (M).Eligible Fees v w ∧
    HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
    HeadTripod.Witness.shortfall (x:=x) P.P
      (fun A => 2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (M).live v w A) I ∧
    0 ≤ (M).target Fees v w ∧ (M).target Fees v w ≤ (t₁) v w ∧ (t₁) v w < 0.227 ∧
    debt + credit - charge ≤ P.price * (headCoeff *
      (0.5 - E + (0.009 + 0.05*(E-0.282)) - (t₁) v w))

theorem middle_offer (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < debt)
    (lo : (Column.y:ℝ) < E) (hi : E < 0.4) (hd : ¬Keep P.P)
    (big : charge < debt + credit) : middleOffer hc hx C ht en m a P z := by
  obtain ⟨v,w,vw,large,_,_,_,q,I,_,path,_,_,adm,short,_⟩ :=
    live_middle_test hc hx C ht en m a z P hp pos lo hi hd
  have hr := hp.1.1.1
  have hm := (hp.1.1.2.resolve_left (fun h => lo.not_ge h.1)).1
  have count : (D).large.card = 2 := card_eq_two.mpr ⟨v,w,vw,large⟩
  have yes : allowed hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a) P := ⟨hi.le.trans (by norm_num),.inl count.ge,⟨P,rfl,.inl pos⟩,fun h => (hm h).elim⟩
  have bad := HeadTripod.Witness.failure (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 P
    (enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) z hr hd
  have no := HeadTripod.observed_noSplit (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Keep P hr
    (fun h => bad (.inl ⟨⟨P,rfl,yes⟩,h⟩))
  have eq : (M).e = E := actual_excess 𝕟 C 𝕃 hc ht en P
  have cap : (M).NoSplit G := by
    intro i k adj
    have le := no i k adj
    rw [HeadTripod.observed_flex,HeadTripod.observed_excess] at le
    refine (live_split hc hx C ht en P Keep i k).trans ?_
    rw [eq,Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))]
    exact le
  have pay := middle_live_pay hc hx C ht en m a P Keep hp pos lo hi
  have nn : 0 ≤ P.price := ((𝔇).positive P.level).le
  have gap := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left (big.trans_le pay) nn) head_nn
  change (M).targetCost < _ at gap
  have e : 0.28299968382075 < (M).e := by rw [eq]; norm_num [Column.y] at lo ⊢; exact lo
  have poles : (M).large = {v,w} := large
  obtain ⟨el,nz,le,lt,estimate⟩ := (M).middle_rate (HeadTripod.child_connected C P) cap vw
    (by rw [poles]; ext; simp) Fees (fun i _ => HeadTripod.poleFee_nn P hx i)
    e (eq.trans_lt hi) (by rw [eq]; linarith only [gap])
  rw [eq] at le lt
  refine ⟨v,w,I,vw,large,el,adm,?_,nz,le,lt,?_⟩
  · have limit := live_amount hc hx C ht en P Keep vw poles path
    rcases short with left|right
    · exact .inl ((limit _).trans_lt left)
    exact .inr ((limit _).trans_lt right)
  rw [sub_le_iff_le_add,←mul_add,←mul_add]
  refine pay.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ head_nn) nn)
  change _ ≤ _ + (M).targetCost
  unfold HeadTripod.Cell.allowance
  linarith only [estimate]

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.middle_offer
