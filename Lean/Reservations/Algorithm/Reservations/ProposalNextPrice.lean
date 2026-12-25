import Reservations.ProposalNextRate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Actual low-site bill with the revised activation table -/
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

def revisedPrice (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (a : Fin L.m → ℝ) (A : ExtraAttachments L) (i : Fin L.m) :=
  countedSiteCost L rx p q t l i +
    (H.enabledNet (A.far a) (A.en rx) (fun j U => A.inc j U + A.pair rx j U) i -
      (lowBonus (revisedRate L rx) (𝒵) A.inc (A.pair rx) i (L.U i) +
        lowBonus (revisedRate L rx) (𝒵) A.inc (A.pair rx) i (L.V i)) -
      H.lowRefund (A.far a) (A.en rx) i) - H.fixed E i

def revisedNet (rx : RationalData x) (H : Z.Selection) (a : Fin L.m → ℝ)
    (A : ExtraAttachments L) (i : Fin L.m) (U : Piece (n+1)) :=
  extraAdd rx H a A i U - lowBonus (revisedRate L rx) Z A.inc (A.pair rx) i U -
    (gamma:ℝ)*A.far a i U - (gamma:ℝ)*(A.inc i U + A.pair rx i U)/2

theorem revised_aggregate (H : (𝒵).Selection) (E : H.plan.Placed C)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (a : Fin L.m → ℝ) (A : ExtraAttachments L) (hz : (L.trial i).z < (k0:ℝ)) :
    revisedPrice rx H E a A i ≤ residualLow L rx i (q i) +
      revisedNet rx H a A i (L.U i) + revisedNet rx H a A i (L.V i) := by
  rw [revisedPrice,countedSiteCost,enabledNet,lowRefund]
  unfold revisedNet extraAdd
  linarith only [low_settlement H E full hq hz,assignedSurplus_nn L rx i,secondSurplus_nn L i]

theorem open_revised_net (H : (𝒵).Selection) (rx : RationalData x) (ha : FarDirections L a)
    (_hq : LowDirections L rx q) (_hw : WitnessDirections L w) (hi : lowOpen L i) (U : Piece (n+1)) :
    let B := supplement L rx
    revisedNet rx H a B i U = extraAdd rx H a B i U -
      lowBonus (revisedRate L rx) (𝒵) B.inc (B.pair rx) i U -
      1.5*(gamma:ℝ)*freeOutput L i U - (gamma:ℝ)*B.mate i U/2 := by
  let B := supplement L rx
  have hm : B.pair rx i U = B.mate i U := ExtraAttachments.Valid.no_upper rx B hi U
  have hs : B.far a i U = freeOutput L i U := by
    rw [ExtraAttachments.far,far_other ha (ExtraAttachments.lowOpen_off hi),zero_add]
    rfl
  have hinc : B.inc i U = freeOutput L i U := rfl
  dsimp only
  rw [revisedNet,hs,hm,hinc]
  ring

theorem revised_closed (H : (𝒵).Selection) (E : H.plan.Placed C)
    (a : Fin L.m → ℝ) (rx : RationalData x) (A : ExtraAttachments L) (hi : ¬lowOpen L i) :
    revisedPrice rx H E a A i = extraPrice rx H E a A i := by
  simp only [revisedPrice,extraPrice,lowBonus,revised_other L rx hi]

theorem table_activation (_H : Z.Selection) (A : ExtraAttachments L) (rx : RationalData x)
    {j α b : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (_hy : j ≤ Sites.y)
    (hr : revisedRate L rx i U = (b:ℝ))
    (hb₁ : b ≤ Sites.Low.assignedCoeff j)
    (ha : 0 ≤ α) (hb : α ≤ b)
    (target : ℚ) {v s : ℝ}
    (hv : v ≤ Z.incoming i U + A.inc i U + A.pair rx i U)
    (ht : (target:ℝ) - v ≤ s) (hs : 0 ≤ s) :
    (Sites.bonus α j target:ℝ) ≤ (gamma:ℝ)/2*Column.phi*j +
      lowBonus (revisedRate L rx) Z A.inc (A.pair rx) i U + (gamma:ℝ)*s/2 := by
  have he := endpoint_excess x U hj (Rat.cast_nonneg.mpr h0)
  have hα := hb₁.trans (Sites.Low.bonus_bounds h0).2.2.2
  have hr' : ∀ e : ℝ, activeGain (α:ℝ) j e ≤ activeGain (b:ℝ) j e := by
    intro e
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hb) (div_nonneg gamma_nn zero_le_two)) (le_max_left ..)
  have ht' : (target:ℝ) - s ≤ Z.incoming i U + A.inc i U + A.pair rx i U :=
    by linarith only [ht,hv]
  have hp : activeGain (α:ℝ) j ((target:ℝ)-s) ≤
      lowBonus (revisedRate L rx) Z A.inc (A.pair rx) i U := by
    rw [lowBonus,he,hr]
    refine (hr' _).trans (active_to_gain (Rat.cast_nonneg.mpr (ha.trans hb)) ?_ ht')
    intro h
    have hj' : 0.24 ≤ j := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [show ((0.24:ℚ):ℝ) = 0.24 by norm_num]; exact h.le
    have hz := (Sites.Low.lookup_out hj').2
    have hzero : b = 0 := le_antisymm (hb₁.trans_eq hz) (ha.trans hb)
    rw [hzero,Rat.cast_zero]
  have shift := gain_shift (e := (j:ℝ)) (Rat.cast_nonneg.mpr ha)
    (Rat.cast_le.mpr (hb.trans hα)) (sub_le_self (target:ℝ) hs)
  simp only [Sites.bonus,Sites.posPart,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_max,Rat.cast_zero,show ((3:ℚ):ℝ) = 3 by norm_num,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.φ = Column.phi from rfl,
    show Sites.γ = gamma from rfl]
  unfold activeGain at shift hp
  linarith only [shift,hp]

end Reservations.Assembly
#print axioms Reservations.Assembly.revised_aggregate
#print axioms Reservations.Assembly.table_activation
