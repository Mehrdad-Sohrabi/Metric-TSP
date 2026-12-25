import Reservations.ProposalNextNumerator
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Applying the certified high bound to the actual unlisted principal charge -/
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

theorem high_head_with_change (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) :
    gross_parentGap hn C L hc hK (T:=T) P - (Column.mu:ℝ)*childReturn L P.P ≤
      headCoeff*(B - (M + outsideCandidates L P)) + priceChange L (bestSplit L) P := by
  obtain ⟨he,hb,_,_⟩ := high_after_return hn C L hc hK P hr hs hl hp
  have hu := (by norm_num [y] : (y:ℝ) < 0.4).trans_le hl
  have heq := childReturn_high L hs hu he.le
  rw [ite_eq_left (hb.le.trans ((rebate_cap E).trans (by norm_num)))] at heq
  rw [heq]
  have h := owes_credit hn C L hc hK P hs hu he.le hp
  rw [ite_eq_left (hb.le.trans ((rebate_cap E).trans (by norm_num)))] at h
  have h₀ := incomingOuter_nn (d:=d) hx P.P
  have eq : outsideCandidates L P = outsideFees L P := by
    rw [outsideCandidates,outsideFees]
    congr 1
    refine sum_congr rfl fun U hU => ?_
    have hk := incoming_noncandidate hn C L hc hK P hr hl h₀ h hU
    exact (min_eq_left (le_max_of_le_right (by linarith only [hk] :
      P.outer U ≤ 1-P.outer U))).symm
  have hd : Child.distribution E = 1 := by
    rw [Child.distribution,min_eq_left (by linarith only [hl])]
  have fee := gross_fee_budget hn C L hc hK (T:=T) P
  rw [hd,one_mul,← eq] at fee
  have loss := (D).loss_peak.le
  rw [mass_after hn C L hc hK (T:=T) P hr] at loss
  have hg := (lt_max_iff.mp (owes_pos hn C L hc hK P hp)).resolve_left (lt_irrefl _)
  rw [gross_parentGap,max_eq_right hg.le,parent_high hl,siteDelta,site_loss_eq,hd,one_mul]
  linarith only [fee,mul_le_mul_of_nonneg_left loss head_nn]

theorem high_head_bound (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) :
    gross_parentGap hn C L hc hK (T:=T) P - (Column.mu:ℝ)*childReturn L P.P ≤
      headCoeff*(B - (M + outsideCandidates L P)) :=
  (high_head_with_change hn C L hc hK P hr hs hl hp).trans
    (add_le_of_nonpos_right (best_nonpos L P))

theorem high_weighted (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) (off : ¬testedWall hn C L hc hK (T:=T) P)
    (μ : Piece (n+1) → ℝ) (hn₀ : ∀ U ∈ 𝒮, 0 ≤ μ U) (hub : ∀ U ∈ 𝒮, μ U ≤ P.outer U)
    (dec : debit 𝒮 P.outer μ ≤ E/2) :
    gross_parentGap hn C L hc hK (T:=T) P - (Column.mu:ℝ)*childReturn L P.P ≤
      headCoeff*(weight M E * numerator 𝒮 P.outer μ) := by
  have he := (high_after_return hn C L hc hK P hr hs hl hp).1
  have h₀ := add_nonneg (D).peak_nn (incomingOuter_nn (d:=d) hx P.P)
  have hm : M ≤ 0.7115 := by
    linarith only [peak_after_return hn C L hc hK P hr hs hl hp,outsideCandidates_nn L P,rebate_cap E]
  have hs' : heavySet L P M ⊆ 𝒮 := filter_subset _ _
  letI : DecidableEq (Piece (n+1)) := fun a b => Classical.propDecidable (a = b)
  have hh := weighted_bound h₀ hm (outsideCandidates_nn L P) hl he.le hn₀ hub hs'
    (fun _ hv => (mem_filter.mp hv).2.le)
    (fun v hv => le_of_not_gt (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩)))
    (by rw [sum_sdiff hs'];exact high_mass hn C L hc hK (T:=T) P hr) dec
    (heavy_count hn C L hc hK (T:=T) P hr he M) (heavyCap hn C L hc hK P hr off)
  exact (high_head_bound hn C L hc hK P hr hs hl hp).trans
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hh) head_nn)

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.high_head_bound
#print axioms Reservations.Laminar.HeadSite.Access.high_weighted
