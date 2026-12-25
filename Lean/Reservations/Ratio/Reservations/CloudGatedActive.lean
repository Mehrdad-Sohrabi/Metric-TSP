import Reservations.CloudGatedPolicy
import Reservations.WallLowReplay

/-! Every row exposed at a dropped threshold is active at a
special threshold of the same region. The nesting of the active
sets is by the size of a row's starting cell, not threshold order. -/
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
local notation "𝕃" => make (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge 𝔇 hx
local notation "𝕗" => portionAt (T:=K₀) C 𝔼 hc ht
local notation "𝕄" => shares C 𝔼 hc ht (T:=K₀) 𝕣
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)


open Laminar.ChainWalls.Pruned
local notation "act" => gated hc hx C ht en m a
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "enabled" => enable hc hx C ht en (act)
local notation "selected" => pick hc hx C ht en (act)
local notation "base" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (enabled) (base) (selected)
local notation "active" => HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
local notation "loc" => HeadTripod.Witness.local_rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (enabled) (base) (selected)
local notation "keep" => procKeep x 𝕣 (rule)
local notation "walls" => procWalls x 𝕣 (rule)

local notation "debt" => regionBalance hc hx C ht en m a
local notation "saw" => fun q => exposed (T:=K₀) 𝕟 C 𝕃 hc ht q (enabled) (selected)
local notation "lengthOf" => fun q : HeadTripod.Rows C =>
  Finset.card (sideOf (paidAdj C (Prod.fst q)) (Prod.snd q))

theorem gated_positive {z : ℝ} (wall : P.P ∈ walls z) : 0 < debt P := by
  obtain ⟨Q,hQ,pos⟩ := wall_due_gate hc hx C ht en (act) P wall
  exact Bands.Region.P_injective hQ ▸ pos

variable (ok : Laminar.HeadSite.Access.FinalCredit C (make (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (make (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

theorem gated_active {z : ℝ} (wall : P.P ∈ walls z)
    (q : HeadTripod.Rows C) (seen : saw q P.P) : q ∈ active (keep z) P := by
  obtain ⟨t,_,drop,reached⟩ := seen
  have yes : q ∈ active (keep t) P := mem_filter.mpr ⟨mem_univ _,reached⟩
  have pos := gated_positive hc hx C ht en m a P wall
  have pending := positive_balance hc hx C ht en m a P ok ha pos
  have other : ¬ ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P := by
    rintro ⟨_,_,lo,_,kind⟩
    have high := fun h => pending_high_kept hc hx C ht en m a (enabled) (selected) t P
      (active_pair hc hx C ht en m a P pos) pending h
    rcases lt_or_ge (Grid.excess x P.P) 0.4 with hi|hi
    · have three := kind.resolve_left hi.not_ge
      exact drop (middle_kept hc hx C ht en m a (enabled) (selected) t P
        (active_pair hc hx C ht en m a P pos) pending pos ⟨lo,hi,by omega⟩).2
    exact drop (high hi)
  by_contra hidden
  apply wall_active_strict hc hx C ht en (act) P wall drop other
  intro r hr
  rcases le_total (lengthOf r) (lengthOf q) with le|le
  · exact lower_visible hc hx C ht en m a P (base) hr yes le
  exact (hidden (lower_visible hc hx C ht en m a P (base) yes hr le)).elim

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.gated_active

