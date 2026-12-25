import Reservations.CloudGatedPolicy
import Reservations.WallLowReplay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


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
local notation "𝕃" => provided (𝔇) hx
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

theorem gated_cases {z : ℝ} (wall : P.P ∈ walls z) :
    0 < debt P ∨ audited hc hx C ht en P := by
  obtain ⟨Q,hQ,pos⟩ := wall_due_gate hc hx C ht en (act) P wall
  exact Bands.Region.P_injective hQ ▸ pos

/-- A direction starting at this cell stops at this cell with any
strict ancestor filter. Its two-source certificate remains valid. -/
theorem common_extend (K : Piece (n+1) → Prop)
    (pass : commonAt (T:=K₀) (hx:=hx) 𝕟 C hc ht P (aboveKeep (fun _ => False) P.P)) :
    commonAt (T:=K₀) (hx:=hx) 𝕟 C hc ht P (aboveKeep K P.P) := by
  intro I hI
  have ok : HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣
      (aboveKeep (fun _ => False) P.P) P.P I := by
    refine ⟨hI.1,?_,hI.2.2⟩
    intro U hu lt h
    apply hI.2.1 U hu lt
    rcases h with eq|⟨_,bad⟩|one
    · exact .inl eq
    · exact bad.elim
    exact .inr (.inr one)
  obtain ⟨u,v,adj,i,mi,j,mj,ij,si,sj,di,dj,price⟩ := pass I ok
  have kept (r : HeadTripod.Rows C) (dest : destination C r = P.P)
      (mem : r ∈ flexDirs 𝕟 C 𝕗 𝕣 (aboveKeep (fun _ => False) P.P) P.P P u v) :
      r ∈ flexDirs 𝕟 C 𝕗 𝕣 (aboveKeep K P.P) P.P P u v := by
    refine mem_filter.mpr ⟨mem_univ _,?_,(mem_filter.mp mem).2.2⟩
    let F := ofBands (𝔇) 𝕟
    let p := sideNode 𝕟 (paidAdj C r.1) r.2
    have fixed (w : Piece (n+1) → ℝ) : (F.chain (aboveKeep K P.P) w p).val = P.P := by
      have seed : aboveKeep K P.P (F.chainSeq (aboveKeep K P.P) w p 0).val := .inl dest
      have eq := Family.chainSeq_stable seed p.val.card
      rw [zero_add] at eq
      exact (congrArg Subtype.val eq).trans dest
    unfold starOf
    apply fixed
  exact ⟨u,v,adj,i,kept i di mi,j,kept j dj mj,ij,si,sj,di,dj,price⟩

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

theorem gated_active {z : ℝ} (wall : P.P ∈ walls z)
    (q : HeadTripod.Rows C) (seen : saw q P.P) : q ∈ active (keep z) P := by
  obtain ⟨t,_,drop,reached⟩ := seen
  have yes : q ∈ active (keep t) P := mem_filter.mpr ⟨mem_univ _,reached⟩
  have other : ¬ ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P := by
    intro rng
    rcases gated_cases hc hx C ht en m a P wall with pos|checked
    · have pending := positive_balance hc hx C ht en m a P ok ha pos
      obtain ⟨_,_,lo,_,kind⟩ := rng
      have high := fun h => pending_high_kept hc hx C ht en m a (enabled) (selected) t P
        (active_pair hc hx C ht en m a P pos) pending h
      rcases lt_or_ge (Grid.excess x P.P) 0.4 with hi|hi
      · have three := kind.resolve_left hi.not_ge
        exact drop (middle_kept hc hx C ht en m a (enabled) (selected) t P
          (active_pair hc hx C ht en m a P pos) pending pos ⟨lo,hi,by omega⟩).2
      exact drop (high hi)
    have yes : enabled (aboveKeep (keep t) P.P) P.P := by
      obtain ⟨hr,hm,_,top,large⟩ := rng
      refine ⟨P,rfl,top.le,?_,⟨P,rfl,.inr checked⟩,fun h => (hm h).elim⟩
      rcases large with high|three
      · exact .inr high
      left
      rw [actual,ite_eq_right hm]
      omega
    have fail := HeadTripod.Witness.failure (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 P
      (enabled) (base) (selected) t rng.1 drop
    exact fail (.inr (.inl ⟨yes,P,rfl,rng,common_extend hc hx C ht P _ (checked.2 rng)⟩))
  by_contra hidden
  apply wall_active_strict hc hx C ht en (act) P wall drop other
  intro r hr
  rcases le_total (lengthOf r) (lengthOf q) with le|le
  · exact lower_visible hc hx C ht en m a P (base) hr yes le
  exact (hidden (lower_visible hc hx C ht en m a P (base) yes hr le)).elim

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.gated_active

