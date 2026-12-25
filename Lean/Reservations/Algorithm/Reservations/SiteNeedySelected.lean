import Reservations.SiteNeedyHead
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The two selected-member charges after actual activation (§12)
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1550000
set_option maxRecDepth 3900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

def needyTarget (L : D.Schedules hx) (i : Fin L.m) :=
  1 - (L.trial i).z - (theta:ℝ) + 0.17

def openDemand (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) (U : Piece (n+1)) :=
  let o := freeOutput L i U
  let m := (supplement L rx).mate i U
  (if unassigned L i U then (gamma:ℝ)*(1-(L.trial i).z)/2 + (Sites.g₀:ℝ) + 0.05775 +
      (gamma:ℝ)*max 0 (needyTarget L i - (o + m))/2 else 0.04575) -
    1.5*(gamma:ℝ)*o - (gamma:ℝ)*m/2

theorem open_extra_net (H : (𝒵).Selection) (rx : RationalData x) (ha : FarDirections L a)
    (_hq : LowDirections L rx q) (_hw : WitnessDirections L w) (hi : lowOpen L i) (U : Piece (n+1)) :
    let B := supplement L rx
    extraNet rx H a B i U = extraAdd rx H a B i U -
      lowBonus (bonusRate L rx) (𝒵) B.inc (B.pair rx) i U -
      1.5*(gamma:ℝ)*freeOutput L i U - (gamma:ℝ)*B.mate i U/2 := by
  let B := supplement L rx
  have hm : B.pair rx i U = B.mate i U := ExtraAttachments.Valid.no_upper rx B hi U
  have hs : B.far a i U = freeOutput L i U := by
    rw [ExtraAttachments.far,far_other ha (ExtraAttachments.lowOpen_off hi),zero_add]
    rfl
  have hinc : B.inc i U = freeOutput L i U := rfl
  dsimp only
  rw [extraNet,hs,hm,hinc]
  ring

theorem open_selected_member (H : (𝒵).Selection) (ha : FarDirections L a)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q) (hw : WitnessDirections L w)
    (hi : lowOpen L i) (hu : U ∈ (L.step i).ends)
    {j : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (hy : j ≤ Sites.y)
    (hr : bonusRate L rx i U = (Sites.Low.assignedCoeff j:ℝ)) :
    (Sites.Low.memberCredit ((L.localPlan (L.site i)).hasLow (L.step i) U)
        (exactRate L rx i) j:ℝ) - lowBase L rx i U (q i U) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x U) + extraNet rx H a (supplement L rx) i U -
      (Sites.Ss:ℝ)*j + stopSaving L U ≤ openDemand L rx i U := by
  let B := supplement L rx
  have he := extra_selected rx H a B hu hj h0 hy
  obtain ⟨hf,_,hh,hc⟩ := Sites.Low.bonus_bounds h0
  have hz := hi.1
  have hy' : cutSum x U - 2 ≤ (y:ℝ) := hj.trans_le (Rat.cast_le.mpr hy)
  have hm := ExtraAttachments.Valid.no_upper rx B hi U
  have hp : (0:ℝ) ≤ B.mate i U := (supplement_bound L rx i U).1
  have hinc : B.inc i U = freeOutput L i U := rfl
  rw [open_extra_net H rx ha hq hw hi U,openDemand]
  rw [Sites.Low.memberCredit]
  by_cases h : (L.localPlan (L.site i)).hasLow (L.step i) U = true
  · have hn : ¬unassigned L i U := by simp [unassigned,h]
    have ht := (low_fixed_at L rx (full _) hz (((hq i).2 hz).1 U hu)).2.2
    have hv : q i U ≤ (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
      rw [hm,hinc]
      linarith only [low_incoming p q t l w hz (hy'.trans y_le_plus),hp,(freeOutput_bounds L i U).1]
    have hg := low_activation H B rx hj h0 hy hr hh le_rfl (1-exactRate L rx i)
      (s := 1-(L.trial i).z-q i U) hv
      (by rw [Rat.cast_sub,Rat.cast_one,exactRate_cast]) (sub_nonneg.mpr ht)
    have hu' : (Sites.assigned j:ℝ) ≤ 0.0915 := by rw [Sites.assigned]; split <;> norm_num
    rw [ite_eq_left h,ite_eq_right hn,assigned_base_price L rx i U (q i U) h hy',
      Rat.cast_add,Rat.cast_add,Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num]
    linarith only [he,hg,hu']
  have hn : unassigned L i U := Bool.eq_false_iff.mpr h
  have hbase : lowBase L rx i U (q i U) = 0 := by
    simp [lowBase,baseLow,lowFixed,lowShortfall,h]
  have ht : freeOutput L i U + B.mate i U ≤
      (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
    rw [hm,hinc]; linarith only [((𝒵).incoming_bounds i U).1]
  have hg := low_activation H B rx hj h0 hy hr hf (Sites.Low.coeff_le_assigned j)
    (1-exactRate L rx i-Sites.θ+Sites.η₀)
    (s := max 0 (needyTarget L i-(freeOutput L i U+B.mate i U))) ht
    (by rw [Rat.cast_add,Rat.cast_sub,Rat.cast_sub,Rat.cast_one,exactRate_cast,
          show (Sites.η₀:ℝ) = 0.17 by norm_num [Sites.η₀]]
        exact le_max_right ..) (le_max_left ..)
  have hn' : (Sites.needy j:ℝ) ≤ 0.1155 :=
    (Rat.cast_le.mpr (min_le_left _ _)).trans_eq (by norm_num)
  rw [ite_eq_right h,ite_eq_left hn,hbase]
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_one,exactRate_cast,Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl]
  linarith only [he,hg,hn']
end Reservations.Assembly
