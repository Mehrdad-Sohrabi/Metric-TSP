import Reservations.SiteNextBill
import Reservations.ProposalNextClear
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Link to the sharpened two-assigned site charge -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 3300000
set_option maxRecDepth 7300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)} {Z : SiteRequests L}
local notation "𝒵" => fundedRequests L p q t l w

variable {T : Finset (Label (n+1))}
open Discount.Cutoff
theorem final_revised_rest (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    Discount.rest rx W (revisedPrice rx H E a (supplement L rx)) i +
       L.price i * siteReserve L i ≤ finalBill rx H a W i := by
  by_cases ho : lowOpen L i
  case neg =>
    rw [siteReserve,openOmission,ite_eq_right (fun h => ho h.1.1),add_zero,
      Discount.rest,revised_closed H E a rx (supplement L rx) ho]
    exact paid_final H E W hc hT ha full hp hq ht hl hw secondary positive i

  rw [final_open rx H a W ho]
  exact revised_rest H E W hc hT ha full hp hq ht hl hw secondary positive i

end Reservations.Assembly
#print axioms Reservations.Assembly.final_revised_rest
end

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

variable {T : Finset (Label (n+1))} {far : Fin (provided (ProjectionBound.band c x s hs) hx).m → ℝ}
open Discount.Cutoff

theorem final_revised_bound (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (hT : Bands.Greedy (𝕃).priorityKey T)
    (ha : FarDirections 𝕃 far) (full : ∀ R, ((𝕃).localPlan R).Full)
    (hp : MediumDirections 𝕃 p) (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t)
    (hl : CountDirections 𝕃 rx l) (hw : WitnessDirections 𝕃 w) (secondary : SecondaryPaid 𝕃 rx w)
    (positive : ∀ i, 0 < ((𝕃).trial i).x) (ok : FinalCredit C 𝕃 (𝕞) (Ω)) :
    (∑ i, Discount.rest rx W (revisedPrice rx H E far (𝔸)) i) +
       revisedRemainder hc hx C ht (𝒵) (𝔸).inc ((𝔸).en rx) ((𝔸).pair rx) rx ≤
    (∑ i, finalBill rx H far W i) + openTotal hc hx C ht (Ω) (𝕞) (𝕒) := by
  have hs := sum_le_sum (s := univ) (fun i _ =>
    final_revised_rest H E W hc hT ha full hp hq hd hl hw secondary positive i)
  rw [sum_add_distrib] at hs
  have bound := revised_bound rx hc hx C ht ok full hq hd
  rw [atSites] at bound
  exact (add_le_add le_rfl bound).trans (by rw [add_comm (openTotal _ _ _ _ _ _ _),← add_assoc];exact add_le_add hs le_rfl)

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.final_revised_bound
