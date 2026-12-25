import Reservations.MixedHeadPenalty
import Reservations.MixedHeadBudget
import Reservations.HeadDropPole
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Head comparison at the physical mixed score
The change to the common-threshold estimate is the sum of the
regional price differences, less the candidate credit. This is
before any choice of mixing weight, so the estimate can also
be used on removed members or with half assignments.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Column Grid Bands.Schedules Assembly HeadPole
open Exterior.Controls.Region (Stage)
open scoped Classical
set_option maxHeartbeats 3800000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (hc : IsMetric c) (L : d.Schedules hx)
  (M : d.Region → Stage.Split)

def priceChange (P : d.Region) :=
  tariffBase L M P - mixedRoom L P.P - (M P).fraction * headCoeff * L.outsideD P

theorem change_sum :
    (∑ P : d.Region, P.price * priceChange L M P) =
      (∑ P : d.Region, P.price * tariffBase L M P) -
      (∑ P : d.Region, P.price * mixedRoom L P.P) -
      headCoeff * L.mixedOutside M := by
  rw [Bands.Schedules.mixedOutside,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun P _ => by unfold priceChange; ring

theorem mixed_debit (ok : EligibleSplit M) :
    (cQ:ℝ)*L.candidateFee - (extCost:ℝ)*L.mixedScore M +
      (∑ U ∈ members c, gapAt hc L U) +
      Grid.bill hc d.u L.removals (L.atFinal jointDue) ≤
      (∑ P : d.Region, P.price * priceChange L M P) +
      2*(cQ:ℝ)*chargeTotal hc d.u (roots c (Fin.last n)) +
      (Ggap:ℝ)*skippedExcess hc x d.u + atSites L (memberBill L) +
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U)) +
      Grid.bill hc d.u L.removals (fun U => Child.tollTerm (Grid.excess x U) +
        Child.joint (Grid.excess x U)) := by
  rw [change_sum,headCoeff]
  linarith only [mixedRoom_grid hc L,tariff_sum hc L M,L.split_sum M hc ok]

end Reservations.Laminar.HeadT1

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Exterior.Controls.Region (Stage)
set_option maxHeartbeats 4700000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n

variable (M : (ProjectionBound.band c x s hs).Region → Stage.Split)

theorem mixed_head_bill :
    Grid.bill hc (𝔇).u (𝕃).removals (fun U => Child.exterior (Grid.excess x U)) +
    Grid.bill hc (𝔇).u (𝕃).removals (fun U => Child.tollTerm (Grid.excess x U) +
      Child.joint (Grid.excess x U)) +
    Grid.bill hc (𝔇).u (𝕃).removals (localRoom (c := c) (s := s) (hs := hs) hx) +
    (gamma:ℝ)*Grid.bill hc (𝔇).u (𝕃).removals (HeadT1.rootOrRestore x 𝕣) =
    Grid.bill hc (𝔇).u (𝕃).removals (fun U =>
      Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)) +
    Grid.bill hc (𝔇).u (𝕃).removals ((𝕃).atFinal HeadPole.jointDue) := by
  unfold Grid.bill localRoom Child.head
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun U _ => by ring

def mixedCharge (β : ℝ) : ℝ :=
  charge hc hx C ht hn2 β + (extCost:ℝ)*((𝕃).plainScore - (𝕃).mixedScore M)
#print axioms mixedCharge

theorem mixed_rows {ε : ℝ} (hε : 0 < ε) :
    ∃ tab, ScheduleNeedOpen hc hx C ht hn2 tab ∧
      (∀ β, headAt hc 𝕃 tab ((𝕃).mixedScore M) β ≤
        mixedCharge hc hx C ht hn2 M β + (gamma:ℝ)*ε) ∧
      HeadRowOpen hc tab 𝕃 ((𝕃).mixedScore M)
        (mixedCharge hc hx C ht hn2 M (tourOpt c) + (gamma:ℝ)*ε) := by
  obtain ⟨tab,htab,h,_⟩ := rows hc hx C ht hn2 hε
  have hm : ∀ β, headAt hc 𝕃 tab ((𝕃).mixedScore M) β ≤
      mixedCharge hc hx C ht hn2 M β + (gamma:ℝ)*ε := by
    intro β
    have hh := h β
    unfold mixedCharge
    unfold headAt at hh ⊢
    linarith only [hh]
  exact ⟨tab,htab,hm,hm (tourOpt c)⟩

theorem mixed_reached (ok : EligibleSplit M)
    (weights : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) (β : ℝ) :
    mixedCharge hc hx C ht hn2 M β - atSites 𝕃 (memberBill 𝕃) ≤
      reachedBalance hc hx C ht weights β +
      (∑ P : (𝔇).Region, P.price * HeadT1.priceChange 𝕃 M P) + (R:ℝ)*(𝕃).art := by
  have h₁ := HeadT1.mixed_debit hc 𝕃 M ok
  have h₃ := headRoom_total (s := s) (hs := hs) hc hx
  have h₄ := mixed_head_bill (s := s) (hs := hs) hc hx
  have h₅ := mul_le_mul_of_nonneg_left (mean_le_reached hc hx C ht hn2 weights) HeadPole.gamma_nn
  unfold mixedCharge charge reachedBalance
  rw [chainRoom_total (s := s) (hs := hs) hc hx]
  linarith only [h₁,h₃,h₄,h₅]

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.mixed_reached
