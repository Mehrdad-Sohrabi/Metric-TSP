import Reservations.ProposalNextRowBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Source capacities and original admissible cuts -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole Column
open Exterior.Proposals
open scoped Classical
set_option maxRecDepth 6900
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "D" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "E" => Grid.excess x P.P

variable {R : d.Region} {A : Piece (n+1)} {p : HeadTripod.Rows C → Prop}

theorem tested_off (hR : P.P ∈ R.children) (hd : Disjoint P.P A)
    (hp : pairSum x P.P A + incomingOuter d P.P < (D).hitMass p) :
    ∃ i ∈ (D).live, p i ∧ 0 < (D).mass i ∧ testedSource C R i ∧ ¬source C i ⊆ A := by
  by_contra! hh
  have high := higher_capacity hn C L hc hK (T:=T) P hR
  have low := normalized_capacity hn C L hc hK (T:=T) P
    (S:=(D).live.filter fun i => source C i ⊆ A) hd (fun _ hi => (mem_filter.mp hi).2)
  refine hp.not_ge (le_trans ?_ (add_le_add low high))
  rw [HeadTripod.Cell.hitMass,HeadTripod.Cell.hitMass,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hn := (D).mass_nn hi
  have h := hh i hi
  split_ifs <;> first | linarith only [hn] | grind

theorem tested_some (hR : P.P ∈ R.children) (hp : incomingOuter d P.P < (D).hitMass p) :
    ∃ i ∈ (D).live, p i ∧ 0 < (D).mass i ∧ testedSource C R i := by
  obtain ⟨i,hi,hp',hm,ht,_⟩ := tested_off hn C L hc hK (T:=T) P (p:=p) hR
    (A:=∅) (by simp) (by simpa [pairSum] using hp)
  exact ⟨i,hi,hp',hm,ht⟩

theorem side_limits (hx : x ∈ subtourLP (n+1)) (hr : 𝕣 ∉ P.P)
    (hA : Admissible.Side x P.P 𝕣 A) :
    pairSum x P.P A < 1 + E ∧ pairSum x P.P (P.P ∪ A)ᶜ < 1 + E := by
  have hd : Disjoint A (P.P ∪ A)ᶜ := disjoint_left.mpr fun _ h k =>
    (mem_compl.mp k) (mem_union_right _ h)
  have hc : P.Pᶜ = A ∪ (P.P ∪ A)ᶜ := by
    ext v
    simp only [mem_union,mem_compl]
    have ht : v ∈ A → v ∉ P.P := fun hv => disjoint_left.mp hA.off hv
    tauto
  have he := Admissible.cut_two (x:=x) hd hc
  have hh := hA.into hx
  have hj := hA.away hx hr
  rw [pairSum_comm] at hh hj
  rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun h => hr (h ▸ mem_univ _))]
  constructor <;> linarith only [he,hh,hj]

def originalCut (P : d.Region) (A : Piece (n+1)) : Prop :=
  Admissible.Side x P.P 𝕣 A ∧
    ∀ B ∈ d.nodes, Disjoint B P.P → B ⊆ A ∨ B ⊆ (P.P ∪ A)ᶜ

theorem tested_both_sides (hr : 𝕣 ∉ P.P) (hR : P.P ∈ R.children) (hA : originalCut P A)
    (hp : 1 + E + incomingOuter d P.P < (D).hitMass p) :
    (∃ i ∈ (D).live, p i ∧ 0 < (D).mass i ∧ testedSource C R i ∧ source C i ⊆ A) ∧
    (∃ i ∈ (D).live, p i ∧ 0 < (D).mass i ∧ testedSource C R i ∧ source C i ⊆ (P.P ∪ A)ᶜ) := by
  obtain ⟨hl,hr'⟩ := side_limits P hx hr hA.1
  have hd : Disjoint P.P (P.P ∪ A)ᶜ := disjoint_left.mpr fun _ h k =>
    (mem_compl.mp k) (mem_union_left _ h)
  obtain ⟨i,hi,hi',hm,ht,ho⟩ := tested_off hn C L hc hK P hR hd ((add_lt_add_left hr' _).trans hp)
  obtain ⟨j,hj,hj',hm',ht',ho'⟩ := tested_off hn C L hc hK P hR hA.1.off.symm
    ((add_lt_add_left hl _).trans hp)
  obtain ⟨h₁,h₂⟩ := row_origin hn C L hc hK P hm
  obtain ⟨h₃,h₄⟩ := row_origin hn C L hc hK P hm'
  exact ⟨⟨i,hi,hi',hm,ht,(hA.2 _ h₁ h₂).resolve_right ho⟩,
    j,hj,hj',hm',ht',(hA.2 _ h₃ h₄).resolve_left ho'⟩

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.tested_off
#print axioms Reservations.Laminar.HeadSite.Access.side_limits
#print axioms Reservations.Laminar.HeadSite.Access.tested_both_sides
