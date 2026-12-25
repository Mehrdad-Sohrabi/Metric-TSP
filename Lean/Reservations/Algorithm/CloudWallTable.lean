import CloudWallMake
import CloudWallFilter
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A complete table of pole shares suffices for all local decisions. -/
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

open HeadTripod.Middle (regional)

variable (P : (ProjectionBound.band c x s hs).Region)
local notation "Kid" => Fin P.children.card
local notation "Sets" => Finset (HeadTripod.Rows C)
local notation "priority" => fun v w S => Small.uncovered x P.P (P.kid v) (P.kid w) (𝕦 P S v w)
local notation "GrossClaim" => δ P - (Gross P - (Bonus) P)


open Reservations.Paper.Proposals Reservations.Paper.SmallCut
local notation "fits" => Scannable hc hx C ht en m P
local notation "wins" => Strongest hc hx C ht en m P


open MetricTSP Paper.Flex
set_option quotPrecheck false
local notation "flow" => amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "allRows" => fun S => S = (D P).live ∨
  ∃ T, S = (liveCell hc hx C ht en P T).live
local notation "discardedRows" => allRows

structure DescribesProfile (v w : Kid) (S : Sets) (q : Profile) : Prop where
  distinct : v ≠ w
  left : members (n+1) q.1.1 = P.kid v
  right : members (n+1) q.1.2 = P.kid w
  mass : ∀ A, amountAt (n+1) q.2.2 A = flow S v w A

local notation "names" => DescribesProfile hc hx C ht P

structure Ready (b : Bundle) : Prop where
  weight : (b.1.1.1:ℝ) = P.price
  region : members (n+1) b.1.1.2 = P.P
  removed : b.1.2.1 = true ↔ P.P ∈ (𝕃).removals
  paid : E P.P ≤ 0.24 → P.P ∈ (𝕃).removals → (b.1.2.2:ℝ) = 𝕀 P.P
  sides : 𝕣 ∉ P.P → ex x P.P ≤ 0.4 → ∀ I, Admissible.Side x P.P 𝕣 I →
    ∃ U ∈ b.2.1, members (n+1) U = I
  sound : ∀ q ∈ b.2.2, ∃ v w S, names v w S q ∧ (allRows) S ∧
    (q.2.1 = true → (D P).large = {v,w} ∧ (discardedRows) S)
  low : ∀ v w S, v ≠ w → (allRows) S → ∃ q ∈ b.2.2, names v w S q
  high : ∀ v w S, v ≠ w → (D P).large = {v,w} → (discardedRows) S →
    ∃ q ∈ b.2.2, names v w S q ∧ q.2.1 = true

variable {xs : List ℚ} {K : Cells} (data : edgeVec (n+1) xs = x)
    (cells : ∀ W, W ∈ (ProjectionBound.band c x s hs).nodes ↔
      ∃ U ∈ K, members (n+1) U = W)

local notation "scene" => (((n+1),xs),n,K)
local notation "inP" => fun (b : Bundle) q => (((scene),b.1),q)
local notation "uAt" => 𝕦 P
local notation "prepared" => Prepared hc hx C ht en m P
local notation "valid" => Ready hc hx C ht en m P

include data

theorem table_values {b : Bundle} (h : valid b) {q : Profile} {v w : Kid} {S : Sets}
    (descr : names v w S q) (L : Cells) :
    let p : Panel := (((((n+1),xs),n,L),b.1),q)
    ((gap p).1:ℝ) = ex x P.P ∧ ((gap p).2.1:ℝ) = uAt S v w ∧
      ((gap p).2.2:ℝ) = (priority) v w S := by
  have mass : flow S v w univ = lesser 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P S v w := by
    rw [amount,filter_true_of_mem (fun _ _ => subset_univ _),less_sum]
  have hq := gap_eq (n+1) xs n L b.1 q
  simp only [data,descr.mass,mass,h.region,descr.left,descr.right] at hq
  exact hq

local notation "Numeric" => fun v w S (q : Profile) =>
  𝕣 ∉ P.P ∧ ex x P.P ≤ 0.4 ∧ uAt S v w ≤ 1/2 ∧
    -HeadTripod.Cell.broadRelief (ex x P.P) < (priority) v w S ∧
    ((E P.P ≤ 0.24 ∧ 0 < (priority) v w S ∧
      (P.P ∈ (𝕃).removals → 2 * uAt S v w + E P.P ≤ 𝕀 P.P)) ∨
      ((Column.y:ℝ) < E P.P ∧ q.2.1 = true))

theorem table_enabled {b : Bundle} (h : valid b) {q : Profile} {v w : Kid} {S : Sets}
    (descr : names v w S q) (L : Cells) :
    Paper.Proposals.enabled (((((n+1),xs),n,L),b.1),q) = true ↔ (Numeric) v w S q := by
  obtain ⟨e,u,g⟩ := table_values hc hx C ht en m P data h descr L
  have free : ¬ n ∈ b.1.1.2 ↔ 𝕣 ∉ P.P := by
    rw [← h.region,mem_members,Fin.val_last]
  simp only [Paper.Proposals.enabled,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,List.contains_iff_mem,free,qualifies_iff,e,u,g]
  refine and_congr_right fun hr => ?_
  have same : ex x P.P = E P.P := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun k => hr (k ▸ mem_univ _))]
    rfl
  have yes : (Column.y:ℝ) = 0.28299968382075 := by norm_num [Column.y]
  rw [same,yes]
  by_cases bound : E P.P ≤ 0.24
  · have rem : (b.1.2.1 = true → 2 * uAt S v w + E P.P ≤ (b.1.2.2:ℝ)) ↔
      (P.P ∈ (𝕃).removals → 2 * uAt S v w + E P.P ≤ 𝕀 P.P) :=
      ⟨fun hi hd => (hi (h.removed.mpr hd)).trans_eq (h.paid bound hd),
       fun hi hd => (hi (h.removed.mp hd)).trans_eq (h.paid bound (h.removed.mp hd)).symm⟩
    rw [rem]
  simp only [bound,false_and,false_or]

include cells

theorem table_test {b : Bundle} (h : valid b) {q : Profile} {v w : Kid} {S : Sets}
    (descr : names v w S q) (I : Paper.Flex.Cell) :
    Paper.Proposals.test ((inP) b q) I = true ↔
      Admissible.Side x P.P 𝕣 (members (n+1) I) ∧
      (∀ A ∈ (𝔇).nodes, Disjoint A P.P → A ⊆ members (n+1) I ∨ A ⊆ (P.P ∪ members (n+1) I)ᶜ) ∧
      HeadTripod.Witness.shortfall (x:=x) P.P
        (fun A => 2 * flow S v w A) (members (n+1) I) := by
  have t := test_iff xs 𝕣 b.1 q I cells
  simp only [data,h.region,descr.mass,Fin.val_last] at t
  exact t

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.table_enabled
#print axioms Reservations.Review.Initial.Access.LowWalls.table_test
