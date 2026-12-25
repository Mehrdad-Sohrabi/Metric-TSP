import Reservations.ProposalNextAdjust
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Full payment of the local adjustments in the new coefficient scheme -/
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


theorem revised_open_adjust (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q)
    {i : Fin (𝕃).m} (hi : lowOpen 𝕃 i) :
    𝕐 i ((𝕃).U i) + 𝕐 i ((𝕃).V i) ≤ openOmission 𝕃 i := by
  have hu : (𝕃).U i ∈ ((𝕃).step i).ends := mem_insert_self ..
  have hv : (𝕃).V i ∈ ((𝕃).step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have free {U : Piece (n+1)} (hU : U ∈ ((𝕃).step i).ends)
      (hh : unassigned 𝕃 i U ∨ keepMate 𝕃 i) : 𝕐 i U ≤ 0 :=
    simple_adjust rx hx C ok hU (revised_simple 𝕃 rx hU ⟨hi,hh⟩ _)
  have nn := omitted_open_nn 𝕃 i
  by_cases hk : keepMate 𝕃 i
  · exact (add_nonpos (free hu (.inr hk)) (free hv (.inr hk))).trans nn
  by_cases he : largeEx 𝕃 i ≤ (y:ℝ)
  · by_cases ht : twoNeedy 𝕃 i
    · exact (add_nonpos (free hu (.inl ht.1)) (free hv (.inl ht.2))).trans nn
    rw [openOmission,ite_eq_left ⟨⟨hi,he⟩,hk,ht⟩]
    rcases open_unassigned hi with h|h
    · exact (add_le_of_nonpos_left (free hu (.inl h))).trans
        (revised_far rx hx C ok full hq hi.1 hv)
    exact (add_le_of_nonpos_right (free hv (.inl h))).trans
      (revised_far rx hx C ok full hq hi.1 hu)
  have hn : soleReverse 𝕃 i := by
    have hz := lt_of_not_ge he
    have hb : largeAssigned 𝕃 i = true := Bool.eq_true_of_not_eq_false fun h =>
      hk (sole_held ⟨hi.1,hz,h⟩)
    exact ⟨hi.1,hz,hi.2.resolve_right (fun h => Bool.false_ne_true (h.symm.trans hb)),hb⟩
  rw [ends_permute 𝕃 i (𝕐 i)]
  exact (add_nonpos (free (smallerEnd_spec 𝕃 i).1 (.inl hn.2.2.1))
    (simple_adjust rx hx C ok (largerEnd_spec 𝕃 i).1 (revised_large_simple 𝕃 rx hi hn.2.1 _))).trans nn

theorem revised_adjustment (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q)
    (hd : HighDirections 𝕃 t) (i : Fin (𝕃).m) :
    𝕐 i ((𝕃).U i) + 𝕐 i ((𝕃).V i) ≤ siteReserve 𝕃 i := by
  by_cases ho : lowOpen 𝕃 i
  · rw [siteReserve,paidOmission,ite_eq_right (fun h => h.2 ho),zero_add]
    exact revised_open_adjust rx hx C ok full hq ho
  have same {U} (hu : U ∈ ((𝕃).step i).ends) :
      𝕐 i U = siteAdjustment hx C (Ω) (𝕞) (rateMap (L:=𝕃) (bonusRate 𝕃 rx)) i U := by
    have he := (original_other 𝕃 rx i hu (fun h => ho h.1)).1
    simp only [siteAdjustment,leakAllowance,changeAt,he]
  rw [same (U:=(𝕃).U i) (mem_insert_self ..),same (U:=(𝕃).V i) (mem_insert_of_mem (mem_singleton_self _))]
  have h := net_adjustment rx hx C ok full hq hd i
  rw [unassignedCost,ite_eq_right ho,add_zero] at h
  exact h.trans (le_add_of_nonneg_right (omitted_open_nn 𝕃 i))

theorem revised_bound (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t) :
    revisedRemainder hc hx C ht (𝒵) (𝔸).inc ((𝔸).en rx) ((𝔸).pair rx) rx ≤
      openTotal hc hx C ht (Ω) (𝕞) (𝕒) + atSites 𝕃 (siteReserve 𝕃) := by
  have valid : rateAllowed (L:=𝕃) (revisedRate 𝕃 rx) := fun i {U} _ => revised_range 𝕃 rx i U
  refine (to_sites hc hx C ht (Ω) (𝕞) (𝕒) ok (rate_allowed _ valid)).trans ?_
  refine add_le_add le_rfl ?_
  rw [siteAdjustments,atSites,atSites]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (revised_adjustment rx hx C ok full hq hd i) (sitePrice_nonneg 𝕃 i)

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.revised_bound
