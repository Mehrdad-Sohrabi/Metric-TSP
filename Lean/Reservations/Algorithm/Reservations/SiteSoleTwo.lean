import Reservations.SiteSolePaid
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The sole selected needy member with unassigned partner in §12. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1700000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)} {Z : SiteRequests L}
local notation "𝒵" => fundedRequests L p q t l w



theorem sole_small_needy (H : (𝒵).Selection) (ha : FarDirections L a)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w) (h : soleOpen L i)
    (hs : smallAssigned L i = false) :
    (gamma:ℝ)*(1-(L.trial i).z)/2 +
      (Sites.bonus (Sites.Low.coeff (exactSmall L rx i)) (exactSmall L rx i)
        (1-exactRate L rx i):ℝ) -
      lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x (smallerEnd L i)) +
      extraNet rx H a (supplement L rx) i (smallerEnd L i) + stopSaving L (smallerEnd L i) +
      1.5*(gamma:ℝ)*freeOutput L i (smallerEnd L i) ≤
        (Sites.Ss:ℝ)*exactSmall L rx i + (gamma:ℝ)*shortLoss L i := by
  let B := supplement L rx
  let U := smallerEnd L i
  obtain ⟨_,_,h0,hy,_⟩ := low_domain L rx i h.1
  have hj := (smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm
  have hu := (smallerEnd_spec L i).1
  have he := extra_selected rx H a B hu hj h0 hy
  have hr : bonusRate L rx i U = (Sites.Low.assignedCoeff (exactSmall L rx i):ℝ) := by
    rw [bonusRate,ite_eq_right (ExtraAttachments.lowOpen_off (sole_open h)),ite_eq_left h.1,ite_eq_left rfl]
  have hm := ExtraAttachments.Valid.no_upper rx B (sole_open h) U
  have hv : mateMass L i ≤ (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
    rw [hm,show B.mate i U = mateMass L i from mate_small rx h]
    exact le_add_of_nonneg_left (add_nonneg ((𝒵).incoming_bounds _ _).1 (freeOutput_bounds L i U).1)
  have hpair : 1-(L.trial i).z-shortLoss L i ≤ mateMass L i := le_max_right ..
  have hg := low_activation H B rx hj h0 hy hr (Sites.Low.bonus_bounds h0).1
    (Sites.Low.coeff_le_assigned _) (1-exactRate L rx i) hv
    (by rw [Rat.cast_sub,Rat.cast_one,exactRate_cast]; linarith only [hpair]) (shortLoss_nn L i)
  have hn : (L.localPlan (L.site i)).hasLow (L.step i) (smallerEnd L i) = false := hs
  have hb : lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) = 0 := by
    simp [lowBase,baseLow,lowFixed,lowShortfall,hn]
  rw [hb,open_extra_net H rx ha hq hw (sole_open h),mate_small rx h]
  dsimp only [B,U] at he hg
  linarith only [he,hg,mul_le_mul_of_nonneg_left hpair gamma_nn]

theorem sole_mixed_credit (rx : RationalData x) (h : soleOpen L i) (hs : smallAssigned L i = false) :
    ((if Sites.Low.isMixed false (exactLarge L rx i) then Sites.γ/5 else 0:ℚ):ℝ) -
      (gamma:ℝ)*(supplement L rx).mate i (largerEnd L i)/2 ≤
        (gamma:ℝ)*high (L.site i) (L.step i)/2 := by
  rw [mate_large rx h,lowMixed,hs]
  split
  · have hp : 0.4 - high (L.site i) (L.step i) ≤ mateMass L i := by
      refine le_trans ?_ (le_max_right ..)
      rw [shortLoss]
      linarith only [h.1,(L.valid i).2.2.1,
        show (k0:ℝ)+(Column.theta:ℝ) ≤ 0.6 by norm_num [k0,Column.theta]]
    rw [Rat.cast_div,show ((5:ℚ):ℝ) = 5 by norm_num,show Sites.γ = gamma from rfl]
    linarith only [mul_le_mul_of_nonneg_left hp gamma_nn]
  rw [Rat.cast_zero]
  linarith only [mul_nonneg gamma_nn ((L.localPlan _).high_bounds hx (L.in_plan i)).1]

def needyCap (L : D.Schedules hx) (i : Fin L.m) :=
  min 0.084 ((gamma:ℝ)*(smallEx L i + largeEx L i)/2)

def soleCharge (L : D.Schedules hx) (i : Fin L.m) :=
  (Sites.G:ℝ) + needyCap L i + (gamma:ℝ)*shortLoss L i +
    (gamma:ℝ)*high (L.site i) (L.step i)/2 - 1.5*(gamma:ℝ)*freeOutput L i (smallerEnd L i)

theorem sole_two_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) (hs : smallAssigned L i = false) :
    extraPrice rx H E a (supplement L rx) i + savingPair L i ≤
      soleCharge L i + (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
          siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i := by
  have h1 := sole_small_needy H ha hq hw h hs
  have h2 := sole_partner H ha hq hw h
  have h3 := sole_mixed_credit rx h hs
  have h4 := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h5 := ends_permute L i (extraNet rx H a (supplement L rx) i)
  have h6 := low_aggregate H E full hq a (supplement L rx) h.1
  have cap : ((min 0.084 (Sites.γ * (exactSmall L rx i + exactLarge L rx i) / 2):ℚ):ℝ) =
      needyCap L i := by
    rw [needyCap,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_add,exactSmall_cast,
      exactLarge_cast,show ((0.084:ℚ):ℝ) = 0.084 by norm_num,show ((2:ℚ):ℝ) = 2 by norm_num]
    rfl
  rw [residualLow,lowPending,lowRequest,hs,Sites.Low.required,ite_eq_right (sole_large rx h).not_ge,
    ite_eq_right Bool.false_ne_true,Sites.Low.needCredit,Rat.cast_add,Rat.cast_add,Rat.cast_add,
    cap,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,exactRate_cast,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl,
    lowMembers,Rat.cast_add,Rat.cast_mul,memberBill_ordered] at h6
  have hm := Grid.sc_le (min_le_left Sites.G
    (Sites.G₂credit + Sites.Pb (exactRate L rx i) (exactLarge L rx i)))
  rw [hs] at h2
  rw [show Sites.γ = gamma from rfl] at h3
  rw [hs,savingPair,soleCharge]
  linarith only [h1,h2,h3,h4,h5,h6,hm,Paths.Global.improvement_nn L i]
end Reservations.Assembly
