import Reservations.ProposalTodayLeakSum
import Reservations.ProposalTodayChange
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The per-site payments of the §8 activation adjustment

High and medium sites pay nothing additional. At low sites we charge
both exterior masses using the incidence quantities b and D'. Extra
directions may consume at most their half-mass credits. Unlisted
cell losses remain separate from these site costs.
-/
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

def extraMass (i : Fin L.m) (U : Piece (n+1)) :=
  (supplement L rx).inc i U + (supplement L rx).mate i U

def assignedExterior (i : Fin L.m) :=
  2.52 * (gamma:ℝ) * (L.trial i).b + 1.26 * (gamma:ℝ) * mateDifference x (L.step i)

def adjustmentBudget (i : Fin L.m) :=
  if (L.trial i).z < (k0:ℝ) then
    assignedExterior L i + (gamma:ℝ)/2*(extraMass L rx i (L.U i) + extraMass L rx i (L.V i))
  else 0

theorem no_supplement {i : Fin L.m} (hi : ¬lowOpen L i) (U : Piece (n+1)) :
    extraMass L rx i U = 0 := by
  have h₀ : (supplement L rx).inc i U = 0 :=
    le_antisymm (le_of_not_gt fun h => hi
      (supplement_active (L:=L) (rx:=rx) (i:=i) (U:=U) (.inl h)).1) (freeOutput_bounds L i U).1
  have h₁ : (supplement L rx).mate i U = 0 :=
    le_antisymm (le_of_not_gt fun h => hi
      (supplement_active (L:=L) (rx:=rx) (i:=i) (U:=U) (.inr h)).1) (supplement_bound L rx i U).1
  rw [extraMass,h₀,h₁,add_zero]

theorem basic_adjustment {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ)) (hi : ¬lowOpen L i) :
    adjustmentBudget L rx i = assignedExterior L i := by
  rw [adjustmentBudget,ite_eq_left hz,no_supplement L rx hi,no_supplement L rx hi,
    add_zero,mul_zero,add_zero]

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
local notation "𝕒" => rateMap (L:=𝕃) (bonusRate 𝕃 rx)
local notation "𝕞" => SiteRequests.extraAt (ExtraAttachments.pair rx (𝔸)) (𝒵) (ExtraAttachments.inc (𝔸))
local notation "Ω" => extraEnabled 𝕃 (ExtraAttachments.en rx (𝔸))

theorem adjustment_at
    (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t)
    (i : Fin (𝕃).m) :
    siteAdjustment hx C (Ω) (𝕞) (𝕒) i ((𝕃).U i) +
    siteAdjustment hx C (Ω) (𝕞) (𝕒) i ((𝕃).V i) ≤ adjustmentBudget 𝕃 rx i := by
  rw [adjustmentBudget]
  split
  next hz =>
    have h {U} (hu : U ∈ ((𝕃).step i).ends) :
        siteAdjustment hx C (Ω) (𝕞) (𝕒) i U ≤ 1.26*(gamma:ℝ)*((𝕃).site i).outer U +
          (gamma:ℝ)*extraMass 𝕃 rx i U/2 := by
      have hl := low_change C 𝕃 rx (Ω) ok hq hz (full _) hu
      rw [siteAdjustment,extraMass,leakAllowance]
      split
      · have hh := mul_nonneg gamma_nn (((𝕃).site i).outer_nn hx U)
        linarith only [hl,hh]
      linarith only [hl,mul_le_mul_of_nonneg_left
        (min_le_right (0.36:ℝ) (((𝕃).site i).outer U)) gamma_nn]
    rw [assignedExterior]
    linarith only [h (U:=(𝕃).U i) (mem_insert_self _ _),
      h (U:=(𝕃).V i) (mem_insert_of_mem (mem_singleton_self _)),exterior_pair 𝕃 i]
  next hz =>
    have h {U} (hu : U ∈ ((𝕃).step i).ends) :
        siteAdjustment hx C (Ω) (𝕞) (𝕒) i U ≤ 0 := by
      have hs := nonlow_simple 𝕃 rx (p:=p) (q:=q) (l:=l) (w:=w) hd (not_lt.mp hz) hu
      rw [siteAdjustment,leakAllowance,ite_eq_left hs,mul_zero,zero_add]
      exact nonlow_change C 𝕃 rx (Ω) ok hd (not_lt.mp hz) hu
    exact add_nonpos (h (mem_insert_self _ _)) (h (mem_insert_of_mem (mem_singleton_self _)))

theorem adjustment_total
    (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t) :
    adjustedRemainder hc hx C ht (𝒵) (𝔸).inc ((𝔸).en rx) ((𝔸).pair rx) rx ≤
      openTotal hc hx C ht (Ω) (𝕞) (𝕒) + atSites 𝕃 (adjustmentBudget 𝕃 rx) := by
  have valid : rateAllowed (L:=𝕃) (bonusRate 𝕃 rx) := fun i {U} _ => bonusRate_range 𝕃 rx i U
  refine (to_sites hc hx C ht (Ω) (𝕞) (𝕒) ok (rate_allowed _ valid)).trans ?_
  refine add_le_add le_rfl ?_
  rw [siteAdjustments,atSites,atSites]
  refine sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left (adjustment_at rx hx C ok full hq hd i)
    (sitePrice_nonneg 𝕃 i)

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.adjustment_total
