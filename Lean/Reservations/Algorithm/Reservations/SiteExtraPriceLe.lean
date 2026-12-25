import Reservations.SiteExtraCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Price transfer at sites with no supplementary low requests
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1350000
set_option maxRecDepth 4800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))} {A : ExtraAttachments L}
local notation "𝒵" => fundedRequests L p q t l w

theorem assigned_closed {i : Fin L.m} (h₁ : smallAssigned L i = true)
    (h₂ : largeAssigned L i = true) : ¬lowOpen L i := by simp [lowOpen,h₁,h₂]

theorem inactive_extra (rx : RationalData x) (H : (𝒵).Selection)
    (E : H.plan.Placed C) (a : Fin L.m → ℝ) (hA : A.Valid H)
    {i : Fin L.m} (hi : ¬lowOpen L i) :
    extraPrice rx H E a A i =
      countedSiteCost L rx p q t l i +
      (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
        (activatedBonus rx (bonusRate L rx) (𝒵) i (L.U i) +
          activatedBonus rx (bonusRate L rx) (𝒵) i (L.V i)) - H.stoppedRefund rx a i) -
            H.fixed E i := by
  have hf (U) : A.far a i U = farPortion L a i U := by
    rw [ExtraAttachments.far,(hA.off hi U).1,add_zero]
  have hp (U) : A.pair rx i U = pairPortion L rx i U := by
    rw [ExtraAttachments.pair,(hA.off hi U).2.2,add_zero]
  have he (U) : A.en rx i U = enabled L rx i U := by
    simp [ExtraAttachments.en,(hA.off hi (L.V i)).2.2,(hA.off hi (L.U i)).2.2]
  have hm (U) : A.inc i U = 0 := (hA.off hi U).2.1
  simp only [extraPrice,enabledNet,enabledAdd,lowBonus,lowRefund,lowAt,stoppedRefund,stoppedAt,
    activatedBonus,hf,hp,he,hm,zero_add,add_zero]

theorem extraPrice_le (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (a : Fin L.m → ℝ) (hA : A.Valid H) (ht : HighDirections L t)
    {i : Fin L.m} (hi : ¬lowOpen L i) :
    extraPrice rx H E a A i ≤ actualPrice rx H E a i := by
  rw [inactive_extra rx H E a hA hi,actualPrice]
  linarith only [siteGain_bound rx p q l w ht i]

theorem extra_rest_le (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (a : Fin L.m → ℝ) (hA : A.Valid H) (ht : HighDirections L t) (W : Realized L T)
    {i : Fin L.m} (hi : ¬lowOpen L i) :
    Discount.rest rx W (extraPrice rx H E a A) i ≤ Discount.rest rx W (actualPrice rx H E a) i :=
  sub_le_sub (mul_le_mul_of_nonneg_left (extraPrice_le rx H E a hA ht hi)
    (sitePrice_nonneg L i)) le_rfl

theorem extra_pair_rest (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hA : A.Valid H) {i : Fin L.m} (hi : lowPairUsed L i) :
    Discount.rest rx W (extraPrice rx H E a A) i ≤
      L.price i * (connectorDue L i - componentFees L i) - 0.70 * localFunds W i -
        L.price i * fixedSurplus W i :=
  (extra_rest_le rx H E a hA ht W (assigned_closed hi.2.2.1 hi.2.2.2)).trans
    (low_pair_rest H E W hc hT ha full hq hi)
end Reservations.Assembly
