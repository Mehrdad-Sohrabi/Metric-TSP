import Reservations.WallBalance
import Reservations.WallMiddlePair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, rule (iii) for a remaining cell strictly between y and 0.4.
The live cut uses the same policy as the subsequent wall purchase.
The exceptional branch is the capped return from the original parent. -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed
open Laminar.HeadSite.Access Laminar.HeadSite
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
  (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : (ProjectionBound.band c x s hs).Region) →
    Fin P.children.card → Fin P.children.card → Prop) (z : ℝ)
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (everyEdge 𝔇 hx) hc ht 𝕣 enable
  (pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht) pick
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P

open HeadPole Laminar.HeadT1 LowWalls
open Exterior.Proposals Exterior.Exchange Exterior.Trees

local notation "𝔼" => everyEdge 𝔇 hx
local notation "𝕗" => portionAt (T:=K₀) C 𝔼 hc ht
local notation "𝕀" => enlarged C 𝕃 en m
local notation "Base" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "G" => edgeGraph (C.tree P)
local notation "Keep" => procKeep x 𝕣 Policy z
local notation "W" => procWalls x 𝕣 Policy z
local notation "Live" => flexTotal 𝕟 C 𝕗 𝕣 (aboveKeep Keep P.P) P.P P
local notation "Flow" => HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (aboveKeep Keep P.P) P
local notation "τ" => transit hc hx C ht en P Keep univ
local notation "credit" => fundedAt hc hx C ht en m a P
local notation "debt" => regionBalance hc hx C ht en m a P

local notation "Billed" => jointOpenBill hc hx C ht en m a P
local notation "cell" => site_lossCell 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "β" => incomingOuter (𝔇) P.P
local notation "chosen" => LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)
local notation "picked" => LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)

def middleTest : Prop :=
  ∃ v w, v ≠ w ∧ (D).large = {v,w} ∧
    ((1 < β ∧ E < 0.299 ∧ 1.11 < (D).b v ∧ 1.11 < (D).b w ∧ (D).targetCost = 0) ∨
    (β ≤ 1 ∧ E + ((D).topDef v + (D).topDef w) + β/2 < 0.577 ∧
      (D).targetCost ≤ 0.06179 ∧
      ∃ q I, (G).Adj v q ∧ ((G).deleteEdges {s(v,q)}).Reachable q w ∧
        2*(HeadTripod.Cell.allowance E + ((D).topDef v + (D).topDef w) - 0.06179) + β < Live v q ∧
        E < Live v q ∧ HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
        HeadTripod.Witness.shortfall (x:=x) P.P (Flow v q) I ∧
        HeadTripod.Witness.deficient (x:=x) P.P (Flow v q) I))

theorem middle_test (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < debt)
    (lo : (Column.y:ℝ) < E) (hi : E < 0.4) (hd : ¬Keep P.P) :
    middleTest hc hx C ht en m a z P := by
  have hr := hp.1.1.1
  have hm := (hp.1.1.2.resolve_left (fun h => lo.not_ge h.1)).1
  have owing := middle_due hc hx C ht en m a P hr hm pos
  have count : (D).large.card = 2 := by
    rw [actual,ite_eq_right hm]
    by_contra h
    exact hd (middle_kept hc hx C ht en m a chosen picked z P (active_pair hc hx C ht en m a P pos) hp pos ⟨lo,hi,h⟩).2
  have pay : HeadTripod.Cell.allowance (D).e + (if β ≤ 1 then β else 0.7115) <
      (D).loss - (D).debit + (D).targetCost := by
    rw [actual,ite_eq_right hm]
    exact middle_pressure_after_return 𝕟 C 𝕃 hc ht P hr hm lo hi owing
  have elo : (Column.y:ℝ) < (D).e := by rwa [actual_excess]
  have ehi : (D).e < 0.4 := by rwa [actual_excess]
  obtain ⟨v,w,vw,large⟩ := card_eq_two.mp count
  refine ⟨v,w,vw,large,?_⟩
  by_cases le : β ≤ 1
  case neg =>
    rw [ite_eq_right le] at pay
    have cap := (D).middle_capped vw (by rw [large]; ext; simp) elo ehi pay
    rw [actual_excess] at cap
    exact .inl ⟨lt_of_not_ge le,cap⟩
  rw [ite_eq_left le] at pay
  have yes : allowed hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a) P := ⟨hi.le.trans (by norm_num),.inl count.ge,⟨P,rfl,.inl pos⟩,fun h => (hm h).elim⟩
  have failed := HeadTripod.Witness.failure (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 P chosen Base picked z hr hd
  have no := HeadTripod.observed_noSplit (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Keep P hr
    (fun h => failed (.inl ⟨⟨P,rfl,yes⟩,h⟩))
  obtain ⟨q,adj,path⟩ := HeadTripod.first_edge ((HeadTripod.child_connected C P) v w) vw
  have upper := no v q adj
  rw [HeadTripod.observed_flex,HeadTripod.observed_excess] at upper
  have high : Live v q ≤ 1+(D).e := by
    rw [actual_excess,Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))]
    linarith only [upper]
  have t : τ ≤ β := by
    obtain ⟨R,hR⟩ := parent_region P hc hr
    have flow := transit_le hc hx C ht en P Keep hR univ
    rw [univ_inter] at flow
    rw [incomingOuter_eq hR]
    exact flow
  have split : 2*(D).lesser v w ≤ Live v q + β := by
    have left := amount_le hc hx C ht en P Keep v q univ
    rw [total_left,total_right] at left
    have hv := (D).large_sub (show v ∈ (D).large by simp [large])
    have hw := (D).large_sub (show w ∈ (D).large by simp [large])
    exact ((D).lesser_le vw hv hw (a:=v) (b:=q) (.refl _) path).trans
      (left.trans (add_le_add le_rfl ((omitted_le_transit hc hx C ht en P Keep v q univ).trans t)))
  have result := (D).middle_live vw (by rw [large]; ext; simp) elo ehi
    (incomingOuter_nn (d:=𝔇) hx P.P) pay split high
  rw [actual_excess] at result
  obtain ⟨small,cost,price,live⟩ := result
  have ex : ∃ I, HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
      HeadTripod.Witness.shortfall (x:=x) P.P (Flow v q) I := by
    by_contra none
    have mass := live.le
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))] at mass
    obtain ⟨edge,ne⟩ := edgeGraph_adj.mp adj
    exact failed (.inr (.inr ⟨⟨P,rfl,v,q,edge,ne⟩,⟨yes,none,.inr ⟨lo,hi⟩,w,vw,large,path⟩,allCuts_pass hc hx C ht P Keep none mass⟩))
  obtain ⟨I,adm,short⟩ := ex
  refine .inr ⟨le,small,cost,q,I,adj,path,price,live,adm,short,
    HeadTripod.Witness.deficient_of_shortfall hx hr adm.1 short⟩

def examinedRegion : Prop :=
  screenedRegion hc hx C ht en m a P ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, (Column.y:ℝ) < E → E < 0.4 →
      ¬ procKeep x 𝕣 Policy t P.P → middleTest hc hx C ht en m a t P

theorem positive_examined (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (pos : 0 < debt) :
    examinedRegion hc hx C ht en m a P := by
  have h := positive_screened hc hx C ht en m a P ok ha pos
  exact ⟨h,fun t _ => middle_test hc hx C ht en m a t P h.1 pos⟩

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.positive_examined
