import CloudWallQualify
import CloudWallDecode
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The machine output is the listing used by the proof. -/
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

structure TicketNames (v w : Kid) (I : Piece (n+1)) (S : Sets) (t : Ticket) : Prop where
  inner : members (n+1) t.2.1 = I
  left : members (n+1) t.2.2.1 = P.kid v
  right : members (n+1) t.2.2.2 = P.kid w
  priority_eq : (t.1:ℝ) = (priority) v w S

local notation "labelled" => TicketNames hc hx C ht P

structure Prepared (r : Paper.Proposals.Row) : Prop where
  weight : (r.1.1:ℝ) = P.price
  node : members (n+1) r.1.2 = P.P
  sound : ∀ t ∈ r.2, ∃ v w I S, fits v w I S ∧ labelled v w I S t
  complete : ∀ v w I S, fits v w I S → ∃ t ∈ r.2, labelled v w I S t

theorem select_ticket {r : Paper.Proposals.Row} (h : Prepared hc hx C ht en m P r) :
    ∃ v w I S, r.2 ≠ [] → wins v w I S ∧ labelled v w I S (best r.2) := by
  by_cases yes : r.2 ≠ []
  · obtain ⟨hit,high⟩ := best_spec yes
    obtain ⟨v,w,I,S,good,name⟩ := h.sound _ hit
    refine ⟨v,w,I,S,fun _ => ⟨⟨good,?_⟩,name⟩⟩
    intro i j J T ok
    obtain ⟨u,inL,info⟩ := h.complete i j J T ok
    rw [← info.priority_eq,← name.priority_eq]
    exact Rat.cast_le.mpr (high _ inL)
  have h₀ := P.two_children
  exact ⟨⟨0,by omega⟩,⟨0,by omega⟩,∅,∅,fun h => (yes h).elim⟩

theorem produced_listing (ok : Laminar.HeadSite.Access.FinalCredit C (𝕃) m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (L : List (𝔇).Region) (nd : L.Nodup) (all : ∀ Q, Q ∈ L)
    (r : (𝔇).Region → Paper.Proposals.Row)
    (valid : ∀ Q, Prepared hc hx C ht en m Q (r Q)) :
    ∃ B rows, BroadListing hc hx C ht en m a B rows ∧
      OnListing B (listing (n+1) (L.map r)) := by
  choose v w I S good using fun Q => select_ticket hc hx C ht en m Q (valid Q)
  let J := L.filter fun Q => !(r Q).2.isEmpty
  let B : Listing (𝔇) := ⟨J.toFinset,v,w,I⟩
  let g := fun Q => ((r Q).1,best (r Q).2)
  have mem (Q) : Q ∈ B.regions ↔ (r Q).2 ≠ [] := by
    change Q ∈ J.toFinset ↔ _
    simp only [J,List.mem_toFinset,List.mem_filter,all,true_and,Bool.not_eq_true',
      ← Bool.not_eq_true,List.isEmpty_iff]
  have label (Q) (f : Q ∈ B.regions) := (good Q ((mem Q).mp f)).2
  have keys : Names B g := ⟨fun Q _ => (valid Q).weight,fun Q _ => (valid Q).node,
    fun Q f => (label Q f).inner,fun Q f => (label Q f).left,fun Q f => (label Q f).right⟩
  refine ⟨B,S,broad_of_strongest hc hx C ht en m a ok ha ?_
    (fun Q f => (good Q ((mem Q).mp f)).1),?_⟩
  · rintro Q ⟨i,j,A,T,ad⟩
    obtain ⟨u,hu,_⟩ := (valid Q).complete _ _ _ _ ad
    apply (mem Q).mpr
    intro e
    rw [e] at hu
    exact List.not_mem_nil hu
  refine keys.result (S:=J) rfl (nd.filter _) ?_
  simp only [Paper.Proposals.collect,List.filter_map,List.map_map,J,g,Function.comp_def]

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.produced_listing
