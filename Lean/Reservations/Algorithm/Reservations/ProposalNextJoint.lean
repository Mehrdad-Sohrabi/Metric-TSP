import Reservations.ProposalNextReturn
import Reservations.ProposalNextGrossLeak
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Transferring the gross unlisted account to final children -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 5200000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "𝔹" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => gross_residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "ℓ" => gross_lossAt hc hx C ht en (𝕀) (𝕓) P
local notation "δ" => gross_leakBill hc hx C ht en m a P


/-- The unlisted bill remaining after applying the incoming child saving. -/
def jointOpenBill :=
  max 0 (gross_openBill hc hx C ht en m a P - (mu:ℝ)*HeadSite.childReturn 𝕃 P.P)

def jointOpenTotal :=
  (∑ P : (𝔇).Region, P.price * jointOpenBill hc hx C ht en m a P) - (poleCost:ℝ)*precision

theorem joint_open_bound :
    gross_openTotal hc hx C ht en m a - grossSavings (c:=c) (s:=s) (hs:=hs) hx ≤
      jointOpenTotal hc hx C ht en m a := by
  rw [gross_openTotal,jointOpenTotal,sub_right_comm]
  refine sub_le_sub ?_ le_rfl
  refine le_trans (sub_le_sub le_rfl (HeadSite.savings_at_birth 𝕃 hc)) ?_
  rw [← sum_sub_distrib]
  exact sum_le_sum fun P _ => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) ((𝔇).positive P.level).le

private theorem release_sites {s f a b d : ℝ} (hl : s ≤ a+f)
    (hs : a-d ≤ b) : s-d ≤ b+f := by
  linarith only [hl,hs]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.joint_open_bound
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

variable {T : Finset (Label (n+1))} {far : Fin (provided (ProjectionBound.band c x s hs) hx).m → ℝ}
open Discount.Cutoff

theorem gross_revised_bound (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t) :
    gross_revisedRemainder hc hx C ht (𝒵) (𝔸).inc ((𝔸).en rx) ((𝔸).pair rx) rx ≤
      jointOpenTotal hc hx C ht (Ω) (𝕞) (𝕒) + atSites 𝕃 (siteReserve 𝕃) := by
  have valid : rateAllowed (L:=𝕃) (revisedRate 𝕃 rx) := fun i {U} _ => revised_range 𝕃 rx i U
  rw [gross_revisedRemainder]
  refine (release_sites (gross_to_sites hc hx C ht (Ω) (𝕞) (𝕒) ok (rate_allowed _ valid))
    (joint_open_bound hc hx C ht (Ω) (𝕞) (𝕒))).trans ?_
  refine add_le_add le_rfl ?_
  rw [siteAdjustments,atSites,atSites]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (revised_adjustment rx hx C ok full hq hd i) (sitePrice_nonneg 𝕃 i)


theorem gross_final_revised_bound (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (hT : Bands.Greedy (𝕃).priorityKey T)
    (ha : FarDirections 𝕃 far) (full : ∀ R, ((𝕃).localPlan R).Full)
    (hp : MediumDirections 𝕃 p) (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t)
    (hl : CountDirections 𝕃 rx l) (hw : WitnessDirections 𝕃 w) (secondary : SecondaryPaid 𝕃 rx w)
    (positive : ∀ i, 0 < ((𝕃).trial i).x) (ok : FinalCredit C 𝕃 (𝕞) (Ω)) :
    (∑ i, Discount.rest rx W (revisedPrice rx H E far (𝔸)) i) +
       gross_revisedRemainder hc hx C ht (𝒵) (𝔸).inc ((𝔸).en rx) ((𝔸).pair rx) rx ≤
    (∑ i, finalBill rx H far W i) + jointOpenTotal hc hx C ht (Ω) (𝕞) (𝕒) := by
  have hs := sum_le_sum (s := univ) (fun i _ =>
    final_revised_rest H E W hc hT ha full hp hq hd hl hw secondary positive i)
  rw [sum_add_distrib] at hs
  have bound := gross_revised_bound rx hc hx C ht ok full hq hd
  rw [atSites] at bound
  exact (add_le_add le_rfl bound).trans (by rw [add_comm (jointOpenTotal _ _ _ _ _ _ _),← add_assoc];exact add_le_add hs le_rfl)

end Physical

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.gross_final_revised_bound
