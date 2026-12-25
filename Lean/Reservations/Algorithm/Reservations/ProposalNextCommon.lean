import Reservations.ProposalNextTested
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A common tree split on the two sides of every original cut -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical
set_option maxHeartbeats 1900000
variable {I V : Type*} (D : Cell I V) {G : SimpleGraph V}

def commonSplit (G : SimpleGraph V) (i j : I) :=
  ∃ a b, G.Adj a b ∧ D.sees G a b i ∧ D.sees G a b j

theorem common_symm {i j : I} (h : D.commonSplit G i j) : D.commonSplit G j i := by
  obtain ⟨a,b,hab,hi,hj⟩ := h
  exact ⟨a,b,hab,hj,hi⟩

theorem triple_sees {v u w : V} (hv : v ∈ D.rem) (hu : u ∈ D.rem) (hw : w ∈ D.rem)
    (sv : Isolates G v u w) (su : Isolates G u v w)
    {i j : I} (hi : D.hitsBoth v u i) (hj : D.hitsTwo v u w j) : D.commonSplit G i j := by
  obtain ⟨a,b,hab,hv',hu',hw'⟩ := sv
  obtain ⟨a',b',hab',hu'',hv'',hw''⟩ := su
  have hi' : D.sees G a b i := ⟨⟨v,hv,hv',hi.1⟩,u,hu,hu',hi.2⟩
  rcases hj with hj|hj|hj
  · exact ⟨a,b,hab,hi',⟨v,hv,hv',hj.1⟩,u,hu,hu',hj.2⟩
  · exact ⟨a,b,hab,hi',⟨v,hv,hv',hj.1⟩,w,hw,hw',hj.2⟩
  exact ⟨a',b',hab',⟨⟨u,hu,hu'',hi.2⟩,v,hv,hv'',hi.1⟩,⟨u,hu,hu'',hj.1⟩,w,hw,hw'',hj.2⟩

end Reservations.Laminar.HeadTripod.Cell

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

local notation "G" => edgeGraph (C.tree P)
local notation "𝕓" => incomingOuter d P.P

/-- The tested directions on opposite shores must share a splitting edge. -/
def testedWall : Prop :=
  ∀ R : d.Region, P.P ∈ R.children → ∀ A, originalCut P A →
    ∃ i ∈ (D).live, ∃ j ∈ (D).live,
      testedSource C R i ∧ testedSource C R j ∧
      source C i ⊆ A ∧ source C j ⊆ (P.P ∪ A)ᶜ ∧ (D).commonSplit G i j

theorem triple_wall (hr : 𝕣 ∉ P.P) (hv : (D).large.card = 3)
    (hp : ∀ v u w, v ≠ u → v ≠ w → u ≠ w → (D).large = {v,u,w} →
      𝕓 < (D).hitMass ((D).hitsBoth v u) ∧
      1 + E + 𝕓 < (D).hitMass ((D).hitsTwo v u w)) :
    testedWall hn C L hc hK (T:=T) P := by
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp (show 2 < (D).large.card by omega)
  obtain ⟨v,u,w,hvu,hvw,huw,hv',hu',hw',sv,su⟩ :=
    HeadTripod.two_ends (HeadTripod.child_connected C P) (p:=fun v => v ∈ (D).large)
      hij hik hjk hi hj hk
  have eq : (D).large = {v,u,w} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hv',hu',hw'⟩
    simp [hv,hvu,hvw,huw]
  obtain ⟨h₁,h₂⟩ := hp v u w hvu hvw huw eq
  intro R hR A hA
  obtain ⟨r,hr',hp',hm,ht⟩ := tested_some hn C L hc hK P hR h₁
  obtain ⟨hs,hp''⟩ := row_origin hn C L hc hK P hm
  obtain ⟨hL,hR'⟩ := tested_both_sides hn C L hc hK P hr hR hA h₂
  have both {j : HeadTripod.Rows C} := (D).triple_sees (j:=j) ((D).large_sub hv') ((D).large_sub hu')
    ((D).large_sub hw') sv su hp'
  rcases hA.2 _ hs hp'' with h|h
  · obtain ⟨t,ht',ht'',_,h₃,h₄⟩ := hR'
    exact ⟨r,hr',t,ht',ht,h₃,h,h₄,both ht''⟩
  obtain ⟨t,ht',ht'',_,h₃,h₄⟩ := hL
  exact ⟨t,ht',r,hr',h₃,ht,h₄,h,(D).common_symm (both ht'')⟩

theorem middle_retention (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals)
    (hl : (y:ℝ) < E) (hu : E < 0.4) (hp : stillOwes hn C L hc hK (T:=T) P) :
    ¬(D).NoSplit G ∨ testedWall hn C L hc hK (T:=T) P ∨
    (∃ v w, v ≠ w ∧ (D).large = {v,w} ∧ E + ((D).topDef v + (D).topDef w) + 𝕓 < 0.577 ∧
      (D).targetCost ≤ 0.06179 ∧
      2*(HeadTripod.Cell.allowance E + 𝕓 + ((D).topDef v + (D).topDef w) - 0.06179) <
        (D).hitMass ((D).hitsBoth v w)) := by
  by_cases no : (D).NoSplit G
  · right
    rcases middle_after_return hn C L hc hK P hr hs hl hu hp with h|⟨v,w,hne,hl',h⟩
    · left
      refine triple_wall hn C L hc hK P hr h.1 ?_
      have hb : 𝕓 ≤ 1 := (h.2.1 no).le.trans (by norm_num)
      exact fun v u w hvu hvw huw hh => by
        have hes := h.2.2 v u w hvu hvw huw (by rw [hh]; ext; simp)
        rw [ite_eq_left hb] at hes
        exact hes
    exact .inr ⟨v,w,hne,by rw [hl'];ext;simp,h.resolve_left (fun hw => hw.1 no)⟩
  exact .inl no

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.triple_wall
#print axioms Reservations.Laminar.HeadSite.Access.middle_retention
