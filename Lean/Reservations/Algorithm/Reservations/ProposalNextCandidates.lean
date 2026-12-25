import Reservations.ProposalNextHeavy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The actual heavy candidate set and the remaining light mass -/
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

def heavyCut (b : ℝ) := max 0.20 (b/2)

def heavySet (r : ℝ) := (𝒬).candidates.filter fun U => heavyCut r < P.outer U

def heavyTotal (r : ℝ) := ∑ U ∈ heavySet L P r, P.outer U

def lightTotal (r : ℝ) := ∑ U ∈ (𝒬).candidates \ heavySet L P r, P.outer U

/-- A wall needs separate funding only if its heavy mass actually exceeds the cap. -/
def overloadedWall : Prop :=
  testedWall hn C L hc hK (T:=T) P ∧
    M + (1+E)*(1-1/((heavySet L P M).card:ℝ)) < heavyTotal L P M

theorem heavyCap_of_not_overloaded (hr : 𝕣 ∉ P.P) (off : ¬overloadedWall hn C L hc hK (T:=T) P) :
    heavyTotal L P M ≤ min (((heavySet L P M).card:ℝ)*M)
      (M + (1+E)*(1-1/((heavySet L P M).card:ℝ))) := by
  let S := (D).rem.filter (fun v => P.kid v ∈ heavySet L P M)
  have he : S.image P.kid = heavySet L P M := by
    ext U
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hv).2
    intro h
    have hf : U ∈ (𝒬).final := (mem_filter.mp (mem_filter.mp h).1).1
    have hu := (𝒬).final_sub hf
    obtain ⟨v,rfl⟩ := P.kid_onto hu
    have hv : v ∈ (D).rem :=
      mem_filter.mpr ⟨mem_univ _,(L.final_iff_not_removed hu).mp hf⟩
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩,rfl⟩
  have h₀ : S ⊆ (D).rem := filter_subset _ _
  by_cases wall : testedWall hn C L hc hK (T:=T) P
  · refine le_min ?_ (le_of_not_gt fun h => off ⟨wall,h⟩)
    rw [heavyTotal,← he,card_image_of_injective _ P.kid_inj,sum_image P.kid_inj.injOn]
    exact ((D).subset_peak h₀).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (incomingOuter_nn hx _)) (by positivity))
  rw [heavyTotal,← he,card_image_of_injective _ P.kid_inj,sum_image P.kid_inj.injOn]
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,zero_mul,div_zero,sub_zero,mul_one,sum_empty]
    exact le_min le_rfl (add_nonneg (add_nonneg (D).peak_nn (incomingOuter_nn hx _))
      (add_nonneg zero_le_one (parent_excess_nn P hx)))
  refine heavy_subset hn C L hc hK P hr wall h₀ h ?_
  intro v hv
  have h' := (mem_filter.mp (mem_filter.mp hv).2).2
  have hv' : (M)/2 < (D).b v := lt_of_le_of_lt (le_max_right _ _) h'
  linarith only [hv']

theorem heavyCap (hr : 𝕣 ∉ P.P) (off : ¬testedWall hn C L hc hK (T:=T) P) :
    heavyTotal L P M ≤ min (((heavySet L P M).card:ℝ)*M)
      (M + (1+E)*(1-1/((heavySet L P M).card:ℝ))) := by
  exact heavyCap_of_not_overloaded hn C L hc hK P hr (fun h => off h.1)

include hn C hc hK T in
theorem candidate_totals (hr : 𝕣 ∉ P.P) (r : ℝ) :
    outsideCandidates L P + (lightTotal L P r + heavyTotal L P r) = 2+E := by
  rw [lightTotal,heavyTotal,sum_sdiff (show heavySet L P r ⊆ (𝒬).candidates from filter_subset _ _)]
  exact high_mass hn C L hc hK (T:=T) P hr

include hn C hc hK T in
theorem heavy_count (hr : 𝕣 ∉ P.P) (he : E < 2) (r : ℝ) :
    (heavySet L P r).card ≤ 19 := by
  have ht : (heavySet L P r).card * (0.20:ℝ) ≤ heavyTotal L P r := by
    rw [heavyTotal,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun U hu => (le_max_left _ _).trans (mem_filter.mp hu).2.le
  have hh : 0 ≤ lightTotal L P r := sum_nonneg fun U _ => P.outer_nn hx U
  have hk : ((heavySet L P r).card:ℝ) < 20 := by
    linarith only [he,ht,hh,candidate_totals hn C L hc hK (T:=T) P hr r,outsideCandidates_nn L P]
  have : (heavySet L P r).card < 20 := by exact_mod_cast hk
  omega

theorem light_mass (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) (off : ¬testedWall hn C L hc hK (T:=T) P) :
    1 - B + (1+E)/((heavySet L P M).card:ℝ) < lightTotal L P M := by
  have hh := peak_after_return hn C L hc hK P hr hs hl hp
  have h₁ := (heavyCap hn C L hc hK P hr off).trans (min_le_right _ _)
  rw [mul_sub,mul_one,mul_one_div] at h₁
  linarith only [hh,h₁,candidate_totals hn C L hc hK (T:=T) P hr (M)]

theorem small_candidate (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) (off : ¬testedWall hn C L hc hK (T:=T) P) :
    heavyCut M ≤ 0.35575 ∧ 0.2885 < lightTotal L P M ∧
      ∃ U ∈ (𝒬).candidates, 0 < P.outer U ∧ P.outer U ≤ heavyCut M := by
  have hcap := rebate_cap E
  have hv : heavyCut M ≤ 0.35575 := by
    refine max_le (by norm_num) ?_
    linarith only [peak_after_return hn C L hc hK P hr hs hl hp,outsideCandidates_nn L P,hcap]
  have hnn : 0 ≤ (1+E)/((heavySet L P M).card:ℝ) :=
    div_nonneg (by linarith only [hl]) (by positivity)
  have h : 0.2885 < lightTotal L P M := by
    linarith only [light_mass hn C L hc hK P hr hs hl hp off,hcap,hnn]
  refine ⟨hv,h,?_⟩
  by_contra! hn'
  have hh : lightTotal L P M ≤ 0 := by
    refine sum_nonpos fun U hu => le_of_not_gt fun hU => ?_
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hu
    exact hb (mem_filter.mpr ⟨ha,hn' U ha hU⟩)
  linarith only [h,hh]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.heavyCap
#print axioms Reservations.Laminar.HeadSite.Access.heavy_count
#print axioms Reservations.Laminar.HeadSite.Access.small_candidate
