import Reservations.ProposalNextAccount
import Reservations.ProposalNextRest
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # All head adjustments on the physical sites are prepaid -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Reservations.Exterior.Proposals
open Bands.Region.Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 8600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (rx : RationalData x)



theorem original_other (i : Fin L.m) {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) (h : ¬ useOrdinary L i U) :
    rateMap (L:=L) (revisedRate L rx) U = rateMap (L:=L) (bonusRate L rx) U ∧
    extraMass L rx i U = 0 := by
  refine ⟨by rw [rateMap_eq _ i hu,rateMap_eq _ i hu];exact ite_eq_right h,?_⟩
  have hf : freeOutput L i U = 0 := by
    apply le_antisymm _ (freeOutput_bounds L i U).1
    exact not_lt.mp fun hp => h ⟨(freeOutput_contact L i hp).1.1,
      .inl (freeOutput_contact L i hp).1.2.2.1.2.1⟩
  have hm : (supplement L rx).mate i U = 0 := by
    apply le_antisymm _ (supplement_bound L rx i U).1
    exact not_lt.mp fun hp => h ⟨(sparse L i hp).1,.inr (sparse L i hp).2.1⟩
  exact (congrArg₂ (· + ·) hf hm).trans (add_zero _)

theorem revised_large_simple {i : Fin L.m} (hi : lowOpen L i) (he : (y:ℝ) < largeEx L i)
    (m : ℝ) :
    Small.Survivor.Simple (Grid.excess x (largerEnd L i))
      (rateMap (L:=L) (revisedRate L rx) (largerEnd L i)) m := by
  have hj : 0.24 ≤ exactLarge L rx i := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast,show ((0.24:ℚ):ℝ) = 0.24 by norm_num]
    exact (show (0.24:ℝ) ≤ y by norm_num [y]).trans he.le
  have hu := (largerEnd_spec L i).1
  by_cases h : useOrdinary L i (largerEnd L i)
  · exact revised_simple L rx hu h m
  rw [(original_other L rx i hu h).1,rateMap_eq _ i hu,bonusRate,
    ite_eq_right (ExtraAttachments.lowOpen_off hi),ite_eq_left hi.1,
    ite_eq_right (smaller_ne_larger L i).symm,(Sites.Low.lookup_out hj).2,Rat.cast_zero]
  exact ⟨exactLarge L rx i,(HeadPole.child_excess_eq (L.site i) (L.removal_parent i hu)).trans
    ((largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm),.inl rfl⟩

theorem outer_far (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    (L.site i).outer U ≤ farLoss (L.site i) (L.step i) := by
  obtain ⟨hl,hr⟩ := L.exterior_bounds i
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  rw [outsideW_eq] at hr
  rw [farLoss_eq,shortLoss]
  have he : U = L.U i ∨ U = L.V i := (mem_insert.mp hu).imp_right mem_singleton.mp
  rcases he with rfl|rfl
  · linarith only [hl,hh,(L.localPlan _).mateDifference_nn (L.in_plan i)]
  linarith only [hr,hh]

section Physical
variable (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable {p : Fin (provided (ProjectionBound.band c x s hs) hx).m → ℝ}
  {q : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ}
  {t l w : Fin (provided (ProjectionBound.band c x s hs) hx).m → ℝ}
local notation "𝒵" => fundedRequests 𝕃 p q t l w
local notation "𝔸" => supplement 𝕃 rx
local notation "𝕒" => rateMap (L:=𝕃) (revisedRate 𝕃 rx)
local notation "𝕞" => SiteRequests.extraAt (ExtraAttachments.pair rx (𝔸)) (𝒵) (ExtraAttachments.inc (𝔸))
local notation "Ω" => extraEnabled 𝕃 (ExtraAttachments.en rx (𝔸))

local notation "𝕐" => siteAdjustment hx C (Ω) (𝕞) (𝕒)


theorem simple_adjust (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    {i : Fin (𝕃).m} {U : Piece (n+1)} (hu : U ∈ ((𝕃).step i).ends)
    (h : Small.Survivor.Simple (Grid.excess x U) (𝕒 U) (𝕞 U)) :
    𝕐 i U ≤ 0 := by
  have hm : U ∈ (𝕃).removals := mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  rw [siteAdjustment,leakAllowance,ite_eq_left h,mul_zero,zero_add]
  exact change_nonpos C 𝕃 (Ω) (𝕞) (𝕒) ok hm (Small.Survivor.simple_target h)

theorem revised_end (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q)
    {i : Fin (𝕃).m} (hz : ((𝕃).trial i).z < (k0:ℝ))
    {U : Piece (n+1)} (hu : U ∈ ((𝕃).step i).ends) :
    𝕐 i U ≤ 1.26*(gamma:ℝ)*min 0.36 (((𝕃).site i).outer U) := by
  have hh := mul_nonneg HeadPole.gamma_nn
    (le_min (by norm_num : (0:ℝ) ≤ 0.36) (((𝕃).site i).outer_nn hx U))
  by_cases ho : useOrdinary 𝕃 i U
  · exact (simple_adjust rx hx C ok hu (revised_simple 𝕃 rx hu ho _)).trans (by linarith only [hh])
  obtain ⟨he,hm⟩ := original_other 𝕃 rx i hu ho
  have hl := low_change C 𝕃 rx (Ω) ok hq hz (full _) hu
  rw [extraMass] at hm
  rw [hm,mul_zero,zero_div] at hl
  have h₀ : changeAt C 𝕃 (Ω) (𝕞) (𝕒) U ≤ 0 := by
    rw [changeAt,he];exact hl
  rw [siteAdjustment,leakAllowance]
  split <;> linarith only [h₀,hh]

theorem revised_far (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q)
    {i : Fin (𝕃).m} (hz : ((𝕃).trial i).z < (k0:ℝ))
    {U : Piece (n+1)} (hu : U ∈ ((𝕃).step i).ends) :
    𝕐 i U ≤ 0.62 * farLoss ((𝕃).site i) ((𝕃).step i) := by
  have h := (min_le_right (0.36:ℝ) _).trans (outer_far 𝕃 i hu)
  linarith only [revised_end rx hx C ok full hq hz hu,
    mul_le_mul_of_nonneg_left h HeadPole.gamma_nn,
    mul_le_mul_of_nonneg_right needy_rates.2.1 (farLoss_nn 𝕃 i),farLoss_nn 𝕃 i]

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.revised_far
