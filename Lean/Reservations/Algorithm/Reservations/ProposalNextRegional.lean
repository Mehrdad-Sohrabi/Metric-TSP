import Reservations.ProposalNextReduced
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The actual nonmixed regional increment pays each high-cell shortage -/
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

local notation "G" => edgeGraph (C.tree P)
local notation "𝕓" => incomingOuter d P.P

local notation "𝒬" => L.localPlan P
local notation "B" => Child.localRebate (Grid.excess x P.P)
local notation "M" => (HeadTripod.Cell.peak (D) + 𝕓)

open HighGrid
local notation "𝒮" => Bands.Region.Schedule.candidates (𝒬)


open Reservations.Exterior.Exchange Reservations.Exterior.Trees
open Reservations.Exterior.Score
local notation "𝕊" => Bands.rootFree P.P
open Reservations.Exterior.Controls.Region (Stage)
theorem conditional_sharp (hr : 𝕣 ∉ P.P) (hu : E < 2)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) :
    ∃ hp : 0 < ν.probEvent (InducesTreeOn 𝕊),
      (∀ U ∈ 𝒮, 0 ≤ conditionalMean P hx ν hp U) ∧
      (∀ U ∈ 𝒮, conditionalMean P hx ν hp U ≤ P.outer U) ∧
      2 + E/2 ≤ exitMean x ν 𝕊 ∧
      HighGrid.debit 𝒮 P.outer (conditionalMean P hx ν hp) ≤ 2 + E - exitMean x ν 𝕊 := by
  have eq := Bands.lift_back hr
  have he : Exterior.Trees.excess x 𝕊 = E := by
    rw [Exterior.Trees.excess,eq,Grid.excess,
      ite_eq_right (show P.P ≠ univ from fun h => hr (h ▸ mem_univ _))]
  have hP : (𝕊).Nonempty := image_nonempty.mp (eq.symm ▸ P.upper.nonempty)
  have he' := he.trans_lt hu
  have hp := tree_probability_pos hx ν 𝕊 hP he'
  have hv (U) (hU : U ∈ 𝒮) := (𝒬).final_sub (mem_filter.mp hU).1
  have sub (U) (hU : U ∈ 𝒮) := (P.mem_children.mp (hv U hU)).2
  have hd (U) (hU : U ∈ 𝒮) : outer P.P U ⊆ cutEdges ((𝕊).image Fin.castSucc) := by
    rw [eq]
    exact outer_in_cut (sub U hU)
  have dis (U) (hU : U ∈ 𝒮) (V) (hV : V ∈ 𝒮) (hne : U ≠ V) :
      Disjoint (outer P.P U) (outer P.P V) :=
    outer_apart (sub U hU) (P.children_disjoint (hv U hU) (hv V hV) hne)
  have heq (U) (hU : U ∈ 𝒮) : lpCost (indicator (outer P.P U)) x = P.outer U := by
    obtain ⟨d,h₁,h₂,_,_⟩ := Bands.physical P hr (𝒬) hU
    rw [Bands.Region.outer,h₁,h₂]
    exact d.lp_indicator
  refine ⟨hp,?_,?_,?_,?_⟩
  · intro U _
    exact sum_nonneg fun z _ =>
      mul_nonneg ((Conditioned.draws 𝕊 hx ν hp).nonneg _) (Nat.cast_nonneg _)
  · intro U hU
    rw [← heq U hU]
    exact Conditioned.decrease 𝕊 hx ν hν hP hp (hd U hU)
  · rw [← he]
    exact (attachment_interval hx ν hν 𝕊 hP he').1
  have hh := lost_mass 𝕊 hx ν hν hP hp 𝒮 (outer P.P) hd dis
  have hm := (attachment_interval hx ν hν 𝕊 hP he').1
  refine le_trans ?_ (hh.trans (by linarith only [hm,he]))
  exact sum_le_sum fun U hU => by rw [heq U hU]; exact le_rfl

def regionalIncrement (ν : TreeDist n (internal x))
    (hp : 0 < ν.probEvent (InducesTreeOn 𝕊)) (s : Stage) :=
  (cQ:ℝ)*HighGrid.fraction E (exitMean x ν 𝕊)*
    (∑ U ∈ 𝒮, conditionalMean P hx ν hp U * s.incrementAt (P.outer U))

theorem high_regional_with_change (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) (off : ¬overloadedWall hn C L hc hK (T:=T) P)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (s : Stage) (ns : s ≠ .combined) :
    ∃ h : 0 < ν.probEvent (InducesTreeOn 𝕊),
      gross_parentGap hn C L hc hK (T:=T) P - (Column.mu:ℝ)*childReturn L P.P ≤
      regionalIncrement L P ν h s + priceChange L (bestSplit L) P := by
  have he := (high_after_return hn C L hc hK P hr hs hl hp).1
  obtain ⟨h,hn₀,hub,hex,dec⟩ := conditional_sharp L P hr he ν hν
  refine ⟨h,?_⟩
  have h₀ := add_nonneg (D).peak_nn (incomingOuter_nn (d:=d) hx P.P)
  have hm : M ≤ 0.7115 := by
    linarith only [peak_after_return hn C L hc hK P hr hs hl hp,outsideCandidates_nn L P,rebate_cap E]
  have hs' : heavySet L P M ⊆ 𝒮 := filter_subset _ _
  have hinc : ∀ z, s.incrementAt z = 2.35*max 0 (0.356-z) := by
    intro z
    cases s
    · exact (ns rfl).elim
    · rfl
    rfl
  have hh : regionalIncrement L P ν h s =
      (cQ:ℝ)*HighGrid.fraction E (exitMean x ν 𝕊)*
        (2.35*numerator 𝒮 P.outer (conditionalMean P hx ν h)) := by
    rw [regionalIncrement,numerator]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun U _ => by rw [hinc,mul_left_comm]
  rw [hh]
  letI : DecidableEq (Piece (n+1)) := fun a b => Classical.propDecidable (a = b)
  have joint := interpolated h₀ hm (outsideCandidates_nn L P) hl he.le hn₀ hub hs'
    (fun _ hv => (mem_filter.mp hv).2.le)
    (fun v hv => le_of_not_gt (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩)))
    (by rw [sum_sdiff hs'];exact high_mass hn C L hc hK (T:=T) P hr) hex dec
    (heavy_count hn C L hc hK (T:=T) P hr he M) (heavyCap_of_not_overloaded hn C L hc hK P hr off)
  exact (high_head_with_change hn C L hc hK P hr hs hl hp).trans (add_le_add joint le_rfl)

theorem high_regional (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) (off : ¬testedWall hn C L hc hK (T:=T) P)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (s : Stage) (ns : s ≠ .combined) :
    ∃ h : 0 < ν.probEvent (InducesTreeOn 𝕊),
      gross_parentGap hn C L hc hK (T:=T) P - (Column.mu:ℝ)*childReturn L P.P ≤
      regionalIncrement L P ν h s := by
  obtain ⟨h,paid⟩ := high_regional_with_change hn C L hc hK P hr hs hl hp (fun hw => off hw.1) ν hν s ns
  exact ⟨h,paid.trans (add_le_of_nonpos_right (best_nonpos L P))⟩

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.conditional_sharp
#print axioms Reservations.Laminar.HeadSite.Access.high_regional
