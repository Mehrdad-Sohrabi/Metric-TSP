import Reservations.CloudGatedCutoff
import Reservations.WallBalance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The extra original-cell tests in rule (iii) make the result
monotone in its active directions. The two-cut alternative is separated
here, since a positive such region is retained at every threshold. -/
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
variable (act : Activation (n+1))
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "enabled" => enable hc hx C ht en act
local notation "selected" => pick hc hx C ht en act
local notation "base" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (enabled) (base) (selected)
local notation "active" => HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
local notation "loc" => HeadTripod.Witness.local_rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (enabled) (base) (selected)
local notation "keep" => procKeep x 𝕣 (rule)
local notation "walls" => procWalls x 𝕣 (rule)
variable {A B : Piece (n+1) → Prop}

theorem cuts_increase {v q : Fin P.children.card}
    (sub : active A P ⊆ active B P)
    (ok : allCuts hc hx C ht P (aboveKeep A P.P) v q) :
    allCuts hc hx C ht P (aboveKeep B P.P) v q := by
  rintro ⟨I,adm,short⟩
  have le := amount_monotone (T:=K₀) (hx:=hx) 𝕟 C hc ht P A B v q sub
  refine ok ⟨I,adm,?_⟩
  rcases short with h|h
  · exact .inl ((le _).trans_lt h)
  exact .inr ((le _).trans_lt h)

theorem rule_increase
    (other : ¬ ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P)
    (sub : active A P ⊆ active B P)
    (on : rule A P.P) : rule B P.P := by
  rcases on with ⟨ok,s,mass⟩ | ⟨_,R,eq,two,_⟩ | ⟨s,⟨ok,test,proof⟩,mass,_⟩
  · rcases s with ⟨R,eq,u,v,edge,ne⟩
    obtain rfl : R = P := Bands.Region.P_injective eq
    exact .inl ⟨ok,⟨R,rfl,u,v,edge,ne⟩,mass.trans_le
      (total_monotone (T:=K₀) (hx:=hx) 𝕟 C hc ht R A B u v sub)⟩
  · obtain rfl : R = P := Bands.Region.P_injective eq
    exact (other two).elim
  rcases s with ⟨R,eq,u,v,edge,ne⟩
  obtain rfl : R = P := Bands.Region.P_injective eq
  have full := mass.trans (total_monotone (T:=K₀) (hx:=hx) 𝕟 C hc ht R A B u v sub)
  have allI := cuts_increase hc hx C ht R sub test
  exact .inr (.inr ⟨⟨R,rfl,u,v,edge,ne⟩,⟨ok,allI,proof⟩,allCuts_pass hc hx C ht R B allI full⟩)

theorem wall_due_gate {z : ℝ} (wall : P.P ∈ walls z) : act.due P.P := by
  obtain ⟨_,_,on⟩ := procWalls_rule x 𝕣 (loc) z wall
  rcases on with ⟨⟨R,eq,ok⟩,_⟩ | ⟨⟨R,eq,ok⟩,_⟩ | ⟨s,pickS,_⟩
  · rw [← eq]; exact ok.2.2.1
  · rw [← eq]; exact ok.2.2.1
  rw [← s.hR]
  exact pickS.1.2.2.1

theorem wall_active_strict {z t : ℝ} (wall : P.P ∈ walls z)
    (drop : ¬ keep t P.P) (other : ¬ ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P) :
    ¬ active (keep z) P ⊆ active (keep t) P := by
  obtain ⟨hr,_,on⟩ := procWalls_rule x 𝕣 (loc) z wall
  intro sub
  have fail := HeadTripod.Witness.failure (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 P (enabled) (base) (selected) t hr drop
  exact fail (rule_increase hc hx C ht en act P other sub on)

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.rule_increase
#print axioms Reservations.Review.Initial.Access.LowWalls.wall_active_strict

