import Reservations.CloudWallSavings
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A polynomial scan may include valid proposals whose scores are not
needed to pay any local bill. The ancestor and case estimates use
precisely the selected proposals, including these extra entries. -/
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

structure BroadMiddleBid (P : (ProjectionBound.band c x s hs).Region) (v w : Fin P.children.card) (I : Piece (n+1))
    (S : Finset (HeadTripod.Rows C)) : Prop where
  input : ProposalData hc hx C ht P v w I S
  remains : P.P ∉ (𝕃).removals
  columns : (D P).large = {v,w}
  earned : ∃ q z : ℝ, 0 ≤ z ∧ z ≤ q ∧ q < 0.287 ∧
    (0.312 ≤ E P.P → q < 0.227) ∧ 0.26 ≤ 𝕦 P S v w ∧
    𝕦 P S v w = 1/2-q+z ∧
    z = Small.reserve x P.P (P.kid v) (P.kid w) + Small.fees x P.P (P.kid v) (P.kid w) ∧
    regional (E P.P) q z ∈ Set.Icc (0:ℝ) 0.08 ∧
    debt P + credit P - P.price * selectedChange 𝕃 P ≤ P.price * (headCoeff * (HeadTripod.Middle.D (E P.P) - q +
      missingMiddle hc hx C ht en m a P - incomingOuter (𝔇) P.P))

structure BroadListing (B : Listing 𝔇) (rows : rowData) : Prop where
  active : ∀ P, (oldLow) P ∨ wanted P → P ∈ B.regions
  proposal : ∀ P ∈ B.regions, dataAt P (B.left P) (B.right P) (B.inner P) (rows P)
  lowBid : ∀ P, (oldLow) P →
    request P ((claimAt) P) (B.left P) (B.right P) (B.inner P) (rows P)
  middleBid : ∀ P, wanted P → BroadMiddleBid hc hx C ht en m a P (B.left P) (B.right P) (B.inner P) (rows P)

variable {B : Listing (ProjectionBound.band c x s hs)}
    {rows : (ProjectionBound.band c x s hs).Region → Finset (HeadTripod.Rows C)} (H : BroadListing hc hx C ht en m a B rows)
include H

theorem broad_valid : RegionList B.regions B.first B.second B.inner 𝕣 := by
  refine ⟨fun P h => (H.proposal P h).free,?_,fun P h => (H.proposal P h).side,
    fun P h => (H.proposal P h).original⟩
  intro P h
  exact ⟨P.kid_mem _,P.kid_mem _,fun eq => (H.proposal P h).distinct (P.kid_inj eq)⟩

theorem broad_leak (P) (hP : P ∈ B.regions) :
    pairSum x P.P (B.inner P \ B.parent P) ≤ 1.5 * ex x (B.inner P) := by
  have top : B.parent P ∈ candidates B.regions B.inner P := cap_mem B.regions B.inner P
  rcases mem_insert.mp top with up|up
  · have empty : B.inner P \ B.parent P = ∅ := by rw [up]; ext; simp
    rw [empty]
    simp only [pairSum,sum_empty,sum_const_zero]
    have hi := (H.proposal P hP).side
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Admissible.cut_ge hx hi.ne hi.root))
  obtain ⟨Q,hQ,hB⟩ := mem_image.mp up
  obtain ⟨hQ,sub,meet⟩ := mem_filter.mp hQ
  rw [← hB]
  have p := H.proposal P hP
  have q := H.proposal Q hQ
  exact selected_ancestor_relief 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 Q (rows Q) (B.left Q) (B.right Q)
    (Bands.node_region P) P.upper.nonempty sub p.side p.original p.upperExcess
    meet q.free q.side q.original q.short q.distinct q.upperExcess q.upper q.gap

theorem broad_cases (P) (hP : P ∈ B.regions) :
    Small.witnessI x P.P (B.inner P) (B.parent P) (B.first P) (B.second P)
      (𝕦 P (rows P) (B.left P) (B.right P)) ∨
    Small.witnessY x P.P (B.inner P) (B.first P) (B.second P)
      (𝕦 P (rows P) (B.left P) (B.right P)) := by
  obtain ⟨sub,mem⟩ := below_cap B.regions B.inner P (cap_mem B.regions B.inner P)
  have p := H.proposal P hP
  exact alternatives 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (rows P) (B.left P) (B.right P)
    p.distinct p.side p.original p.short mem sub

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.broad_valid
#print axioms Reservations.Review.Initial.Access.LowWalls.broad_leak
#print axioms Reservations.Review.Initial.Access.LowWalls.broad_cases
