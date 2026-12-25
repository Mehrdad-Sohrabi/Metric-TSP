import Reservations.CloudWallTrigger
import Reservations.CloudWallUnused
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Test against the exact selected change. The deduction for missing
directions remains available before applying the no-split estimate. -/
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
local notation "charge" => P.price * selectedChange 𝕃 P
local notation "t₁" => fun v w => (1+E)/2 - HeadTripod.Cell.lesser (M) v w +
  HeadTripod.Cell.target (M) Fees v w

local notation "boost" => allowBoost 𝕃 P

def selectedOffer : Prop :=
  0 < debt ∧
  ∃ v w I, v ≠ w ∧ (D).large = {v,w} ∧ (M).extended Fees v w boost ∧
    HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
    HeadTripod.Witness.shortfall (x:=x) P.P
      (fun A => 2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (M).live v w A) I ∧
    0 ≤ (M).target Fees v w ∧ (M).target Fees v w ≤ (t₁) v w ∧ (t₁) v w < 0.287 ∧
    (boost = 0 → (t₁) v w < 0.227) ∧
    HeadTripod.Middle.regional E ((t₁) v w) ((M).target Fees v w) ∈ Set.Icc (0:ℝ) 0.08

theorem selected_offer (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < debt)
    (lo : (Column.y:ℝ) < E) (hi : E < 0.4) (hd : ¬Keep P.P)
    (big : charge - P.price * (headCoeff * boost) < debt + credit) : selectedOffer hc hx C ht en m a P z := by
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

  have pay := pay_with_outer hc hx C ht en m a P hp pos lo hi
  have nn : 0 ≤ P.price := ((𝔇).positive P.level).le
  have press : P.price * (headCoeff * (-boost)) < debt + credit - charge := by
    linarith only [big]
  have pressure := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left (press.trans_le pay) nn) head_nn
  have gap : HeadTripod.Cell.allowance E - boost < (M).loss - (M).extraDebit Fees := by
    change HeadTripod.Cell.allowance E - boost < (M).loss - (D).extraDebit Fees
    linarith only [pressure,split_second hc hx C ht en P Keep,missing_second_paid hc hx C ht en P Keep hr]
  have e : 0.28299968382075 < (M).e := by rw [eq]; norm_num [Column.y] at lo ⊢; exact lo
  have poles : (M).large = {v,w} := large
  obtain ⟨el,nz,le,lt,narrow⟩ := (M).extended_rate (HeadTripod.child_connected C P) cap vw
    (by rw [poles]; ext; simp) Fees (fun i _ => HeadTripod.poleFee_nn P hx i)
    e (eq.trans_lt hi) (b:=boost) (by rw [eq];exact boost_upper _ _) (by
      rw [HeadTripod.Cell.relief,ite_eq_left ⟨e,eq.trans_lt hi⟩,eq]
      unfold HeadTripod.Cell.allowance at gap
      linarith only [gap])
  rw [eq] at le lt narrow
  refine ⟨pos,v,w,I,vw,large,el,⟨adm.1,fun _ _ _ h => h.elim,adm.2.2⟩,?_,nz,le,lt,narrow,
    HeadTripod.Middle.capped _ _ _⟩
  · have limit := live_amount hc hx C ht en P Keep vw poles path
    rcases short with left|right
    · exact .inl ((limit _).trans_lt left)
    exact .inr ((limit _).trans_lt right)

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.selected_offer
