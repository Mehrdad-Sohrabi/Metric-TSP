import Reservations.HeadDropSplit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Removing the first-drop and skipped charges from the joint comparison
After the first and skipped payments, the second loss is the actual
weighted sum of remaining shares except for the selected share. Each
cell retains its local amount and its children's supplemental allowances.
-/
noncomputable section
namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 4900000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n
local notation "𝕪" => HeadT1.localMass 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣
local notation "𝔻" => HeadT1.secondCost 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣

theorem drop_sum :
    (∑ P : (𝔇).Region, P.price * 𝕪 (HeadT1.regionNode 𝕟 P)) ≤
      (𝕃).exterior + ∑ P : (𝔇).Region, P.price * 𝔻 P := by
  simp_rw [HeadT1.local_split,mul_add,sum_add_distrib]
  exact add_le_add (HeadT1.first_paid 𝕟 C 𝕃 hc ht W 𝕣) le_rfl

def secondBalance (β : ℝ) :=
  HeadPole.headCoeff * (∑ P : (𝔇).Region, P.price * 𝔻 P) -
    ((𝕃).sumFinal extraHead +
      ∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals, ownRoom (x := x) (s := s) (hs := hs) hc U) -
    (poleCost:ℝ)*(3/2-β+precision)

theorem local_le_second (hw : HeadT1.PrefersRemaining C 𝕃 W) (β : ℝ) :
    localBalance hc hx C ht W β ≤ secondBalance hc hx C ht W β := by
  have h₁ := chainLocal_payment hc hx C ht W hw
  have h₂ := room_sum (s := s) (hs := hs) hc hx
  have h₃ := mul_le_mul_of_nonneg_left (drop_sum hc hx C ht W) HeadPole.head_nn
  unfold localBalance secondBalance
  unfold HeadPole.headCoeff at h₁ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem reached_le_second (hw : HeadT1.PrefersRemaining C 𝕃 W) (β : ℝ) :
    reachedBalance hc hx C ht W β ≤ secondBalance hc hx C ht W β :=
  (reached_le_localBalance hc hx C ht W hw β).trans (local_le_second hc hx C ht W hw β)

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.reached_le_second
