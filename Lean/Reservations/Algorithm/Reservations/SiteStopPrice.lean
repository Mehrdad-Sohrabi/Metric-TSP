import Reservations.SiteStopBound
import Reservations.SiteLowBonus
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The adjusted payment at the common stopping threshold
The same amount is removed from the aggregate head charge and from
the individual assignment prices. All proposal debts are unchanged.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 2500000
set_option maxRecDepth 6700
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
variable (rx : RationalData x)



def restoredCharge {Z : SiteRequests 𝕃} (H : Z.Selection) (a : Fin (𝕃).m → ℝ) (β : ℝ) :=
  retainedCharge hc hx C ht (activated 𝕃 rx) (H.stopAt (farPortion 𝕃 a)) β -
    atSites 𝕃 (H.stoppedRefund rx a)

theorem restored_pair {p : Fin (𝕃).m → ℝ} {q : Fin (𝕃).m → Piece (n+1) → ℝ}
    {t l w : Fin (𝕃).m → ℝ} (H : (fundedRequests 𝕃 p q t l w).Selection)
    (E : H.plan.Placed C) {a : Fin (𝕃).m → ℝ} (ha : FarDirections 𝕃 a)
    (K : H.Additional C (farPortion 𝕃 a)) (P : pairCovered 𝕃 rx C)
    (hT : HighDirections 𝕃 t) (hw : WitnessDirections 𝕃 w) (β : ℝ) :
    restoredCharge hc hx C ht rx H a β -
      atSites 𝕃 (memberBill 𝕃) ≤ pairedBalance hc hx C ht rx (fundedRequests 𝕃 p q t l w) β +
      atSites 𝕃 (fun i => H.enabledNet (farPortion 𝕃 a) (enabled 𝕃 rx) (pairPortion 𝕃 rx) i -
        siteGain 𝕃 rx i (t i) (q i) - H.stoppedRefund rx a i) + (R:ℝ)*(𝕃).art := by

  have h := priced_pair hc hx C ht rx H E ha K P hT hw β
  let b := fun i => H.enabledNet (farPortion 𝕃 a) (enabled 𝕃 rx) (pairPortion 𝕃 rx) i -
    siteGain 𝕃 rx i (t i) (q i)
  have eq : atSites 𝕃 (fun i => b i - H.stoppedRefund rx a i) =
      atSites 𝕃 b - atSites 𝕃 (H.stoppedRefund rx a) := by
    simp only [atSites,mul_sub,sum_sub_distrib]
  dsimp only [b] at eq
  rw [eq,restoredCharge]
  linarith only [h]

local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n

theorem stopped_payment {Z : SiteRequests 𝕃} (H : Z.Selection) (a : Fin (𝕃).m → ℝ)
    (safe : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 →
      Stops 𝕟 C 𝕃 hc ht (stoppedLifts 𝕃 𝕣) hn2 ht 𝕣
        (eraseAt (T:=K₀) C 𝕃 𝕣 (activated 𝕃 rx) (H.stopAt (farPortion 𝕃 a))) z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ tab, StoppedOpen hc hx C ht hn2 tab ∧
      ∀ β, headAt hc 𝕃 tab ((𝕃).mixedScore 𝕄) β ≤
        restoredCharge hc hx C ht rx H a β + (gamma:ℝ)*ε := by
  obtain ⟨tab,need,price⟩ := stopped_rows hc hx C ht hn2
    (geometric_bound 𝕟 C 𝕃 hc ht 𝕣 (activated 𝕃 rx) (H.stopAt (farPortion 𝕃 a)) hn2 ht) safe he
  refine ⟨tab,need,fun β => ?_⟩
  refine (price ((𝕃).mixedScore 𝕄) β).trans ?_
  rw [restoredCharge,retainedCharge,← H.sum_stop C rx a hc]
  unfold siteHeadCharge
  rw [mul_sub]
  exact le_of_eq (by ring)

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.restored_pair
#print axioms Reservations.Review.Initial.Access.stopped_payment
