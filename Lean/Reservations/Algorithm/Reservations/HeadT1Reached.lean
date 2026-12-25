import Reservations.HeadT1Path
import Reservations.HeadT1Prefix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Combining the path tour and the shared threshold at every chain depth
No extra payment is charged for a descendant when any cell above it
already stopped the direction. The conclusion applies to the actual
head integral in the manuscript.
-/
noncomputable section
namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Paths.Global
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
  (weights : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n

theorem mean_le_reached :
    mean hc hx C ht hn2 ≤ 2 * chargeTotal hc (𝔇).u (roots c 𝕣) +
      reachedLoss 𝕟 C 𝕃 hc ht (T := K₀) weights 𝕣 +
      Grid.bill hc (𝔇).u (𝕃).removals (HeadT1.rootOrRestore x 𝕣) := by
  obtain ⟨g,hg,dom,price⟩ := paperNeedBound_reachedLoss 𝕟 C 𝕃 hc ht hn2 ht 𝕣 weights
  refine ((intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (integrable hc hx C ht hn2) hg dom).trans price).trans ?_
  have h := HeadT1.clear_all C 𝕃 hc ht (T := K₀) 𝕣
  linarith only [h]

def reachedBalance (β : ℝ) : ℝ :=
  (gamma:ℝ)*reachedLoss 𝕟 C 𝕃 hc ht (T := K₀) weights 𝕣 -
    (∑ U ∈ members c, chainRoom (s := s) (hs := hs) hc hx U) -
    ((mu:ℝ)*gamma*(𝕃).exterior + (poleCost:ℝ)*(3/2-β+precision))

theorem reached_le_chain (β : ℝ) :
    reachedBalance hc hx C ht weights β ≤ chainBalance hc hx C ht weights β := by
  have h := reachedLoss_le 𝕟 C 𝕃 hc ht (T := K₀) weights 𝕣
  rw [discardAverage_eq_cells] at h
  change reachedLoss 𝕟 C 𝕃 hc ht (T := K₀) weights 𝕣 ≤ losses hc hx C ht weights at h
  unfold reachedBalance chainBalance
  rw [sum_sub_distrib,← mul_sum,← losses_members hc hx C ht weights]
  exact sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left h HeadPole.gamma_nn) le_rfl) le_rfl

theorem charge_reached (β : ℝ) :
    charge hc hx C ht hn2 β - atSites 𝕃 (memberBill 𝕃) ≤
      reachedBalance hc hx C ht weights β + (R:ℝ)*(𝕃).art := by
  have h₁ := (𝕃).plain_debit hc
  have h₂ := HeadT1.paper_memberBill hc 𝕃
  have h₃ := headRoom_total (s := s) (hs := hs) hc hx
  have h₄ := joint_local (s := s) (hs := hs) hc hx
  have h₅ := mul_le_mul_of_nonneg_left (mean_le_reached hc hx C ht hn2 weights) HeadPole.gamma_nn
  unfold charge reachedBalance
  rw [PricedHead.head_split hc 𝕃,chainRoom_total (s := s) (hs := hs) hc hx]
  linarith only [h₁,h₂,h₃,h₄,h₅]

variable {tree : Finset (Label (n+1))}
  {g : Paths.Global.Ledger} {u : TourTerms} {β : ℝ}

theorem path_reached (witness : Realized 𝕃 tree)
    (h : PaperComparisons hc ((C.fullPrescription K₀).links 𝕃 hc ht) witness 𝕣 g u)
    (full : ∀ R, ((𝕃).localPlan R).Full) (hb : β ≤ Paths.Global.upper 𝕃 K₀ witness g u) :
    let links := (C.fullPrescription K₀).links 𝕃 hc ht
    links.path - pathAt hc links witness (𝕃).sideCredit β +
      (charge hc hx C ht hn2 β - atSites 𝕃 (memberBill 𝕃)) ≤
        reachedBalance hc hx C ht weights β - atSites 𝕃 (improvement 𝕃) := by
  dsimp only
  linarith only [charge_reached hc hx C ht hn2 weights β,paper_path_transfer h full hb]

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.path_reached
