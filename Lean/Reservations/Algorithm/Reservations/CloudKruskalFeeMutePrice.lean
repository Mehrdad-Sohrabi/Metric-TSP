import Reservations.ProposalNextSolePaid
import Reservations.SpokeAdvanceSideSolo
import Reservations.CloudKruskalFeeMuteBounds
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Retain the coefficient of the activated head row at a low site
whose smaller member has only the kept mate as its new contact. -/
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

theorem table_row_activation (_H : Z.Selection) (A : ExtraAttachments L) (rx : RationalData x)
    {j α b : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (_hy : j ≤ Sites.y)
    (hr : revisedRate L rx i U = (b:ℝ))
    (hb₁ : b ≤ Sites.Low.assignedCoeff j)
    (ha : 0 ≤ α) (hb : α ≤ b)
    (target : ℚ) {v s : ℝ}
    (hv : v ≤ Z.incoming i U + A.inc i U + A.pair rx i U)
    (ht : (target:ℝ) - v ≤ s) (hs : 0 ≤ s) :
    (Sites.bonus α j target:ℝ) ≤ (gamma:ℝ)/2*Column.phi*j +
      lowBonus (revisedRate L rx) Z A.inc (A.pair rx) i U  + (gamma:ℝ)*α*s/2 := by
  have he := endpoint_excess x U hj (Rat.cast_nonneg.mpr h0)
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
  have hm : max 0 ((target:ℝ)-(3+(Column.phi:ℝ))*j) ≤
      max 0 ((target:ℝ)-s-(3+(Column.phi:ℝ))*j)+s := by
    refine max_le (add_nonneg (le_max_left ..) hs) ?_
    linarith only [le_max_right 0 ((target:ℝ)-s-(3+(Column.phi:ℝ))*j)]
  have shift := mul_le_mul_of_nonneg_left hm
    (mul_nonneg gamma_nn (Rat.cast_nonneg.mpr ha))
  simp only [Sites.bonus,Sites.posPart,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_max,Rat.cast_zero,show ((3:ℚ):ℝ) = 3 by norm_num,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.φ = Column.phi from rfl]
  rw [show Sites.γ = Column.gamma from rfl]
  unfold activeGain at hp
  linarith only [shift,hp]

def rowCost (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  (gamma:ℝ)*(1+(Sites.Low.coeff (exactSmall L rx i):ℝ))*(L.trial i).b/2 +
    (gamma:ℝ)*high (L.site i) (L.step i)

def keptCost (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  0.638 + rowCost L rx i + (gamma:ℝ)*high (L.site i) (L.step i)/2

theorem kept_row_price (H : (𝒵).Selection) (ha : FarDirections L a)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w) (h : lowOpen L i) (hk : keepMate L i)
    (hs : smallAssigned L i = false) :
    (gamma:ℝ)*(1-(L.trial i).z)/2 +
      (Sites.bonus (Sites.Low.coeff (exactSmall L rx i)) (exactSmall L rx i)
        (1-exactRate L rx i):ℝ) -
      lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x (smallerEnd L i)) +
      revisedNet rx H a (supplement L rx) i (smallerEnd L i) + stopSaving L (smallerEnd L i) +
      1.5*(gamma:ℝ)*freeOutput L i (smallerEnd L i) ≤
        (Sites.Ss:ℝ)*exactSmall L rx i + rowCost L rx i := by
  let B := supplement L rx
  let U := smallerEnd L i
  obtain ⟨_,_,h0,hy,_⟩ := low_domain L rx i h.1
  have hj := (smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm
  have hu := (smallerEnd_spec L i).1
  have he := extra_selected rx H a B hu hj h0 hy
  have hr := revised_ordinary L rx hu ⟨h,.inr hk⟩ hj
  have hm := ExtraAttachments.Valid.no_upper rx B h U
  have hv' : B.mate i U = mateMass L i := ite_eq_left ⟨h,hk,hu,
    .inl ((smallerEnd_spec L i).2.trans_le (high_small_bound L i))⟩
  have hv : mateMass L i ≤ (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
    rw [hm,hv']
    exact le_add_of_nonneg_left (add_nonneg ((𝒵).incoming_bounds _ _).1 (freeOutput_bounds L i U).1)
  have hpair : 1-(L.trial i).z-shortLoss L i ≤ mateMass L i := le_max_right ..
  have hg := table_row_activation H B rx hj h0 hy hr (Sites.Low.coeff_le_assigned _)
    (Sites.Low.bonus_bounds h0).1 le_rfl (1-exactRate L rx i) hv
    (by rw [Rat.cast_sub,Rat.cast_one,exactRate_cast]; linarith only [hpair]) (shortLoss_nn L i)
  have hn : (L.localPlan (L.site i)).hasLow (L.step i) (smallerEnd L i) = false := hs
  have hb : lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) = 0 := by
    simp [lowBase,baseLow,lowFixed,lowShortfall,hn]
  rw [hb,open_revised_net H rx ha hq hw h,hv']
  dsimp only [B,U] at he hg
  have hb : (Sites.Low.coeff (exactSmall L rx i):ℝ) ≤ 1 :=
    (Rat.cast_le.mpr (Sites.Low.bonus_bounds h0).2.1).trans_eq Rat.cast_one
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb ((L.localPlan _).high_bounds hx (L.in_plan i)).1) gamma_nn
  rw [shortLoss] at hg hpair
  rw [rowCost]
  linarith only [he,hg,hh,mul_le_mul_of_nonneg_left hpair gamma_nn]

theorem kept_sole_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) (hs : smallAssigned L i = false) :
    revisedPrice rx H E a (supplement L rx) i + savingPair L i ≤
      keptCost L rx i + (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
          siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i := by
  have h1 := kept_row_price H ha hq hw (sole_open h) (sole_held h) hs
  have h2 := sole_partner H ha hq hw h
  have h3 := sole_mixed_credit rx h hs
  have h4 := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h5 := ends_permute L i (revisedNet rx H a (supplement L rx) i)
  rw [large_net_eq rx H a (supplement L rx) i h.2.1] at h5
  have h6 := revised_aggregate H E full hq a (supplement L rx) h.1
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
  rw [hs,savingPair,keptCost]
  have hG := Grid.sc_le (by decide +kernel : Sites.G ≤ 554/1000)
  push_cast at hG
  have hf := mul_nonneg gamma_nn (freeOutput_bounds L i (smallerEnd L i)).1
  have hn : needyCap L i ≤ 0.084 := min_le_left ..
  linarith only [h1,h2,h3,h4,h5,h6,hm,hG,hf,hn,Paths.Global.improvement_nn L i]

theorem kept_reverse_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleReverse L i) (hk : keepMate L i) :
    revisedPrice rx H E a (supplement L rx) i + savingPair L i ≤
      keptCost L rx i + (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
          siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i := by
  have hs := h.2.2.1
  have h1 := kept_row_price H ha hq hw (reverse_open h) hk hs
  have h2 := reverse_partner H ha hq hw h
  have h3 := reverse_base rx h (q i (largerEnd L i))
  have h4 := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h5 := ends_permute L i (revisedNet rx H a (supplement L rx) i)
  rw [large_net_eq rx H a (supplement L rx) i h.2.1] at h5
  have h6 := revised_aggregate H E full hq a (supplement L rx) h.1
  have cap : ((min 0.084 (Sites.γ * (exactSmall L rx i + exactLarge L rx i) / 2):ℚ):ℝ) =
      needyCap L i := by
    rw [needyCap,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_add,exactSmall_cast,
      exactLarge_cast,show ((0.084:ℚ):ℝ) = 0.084 by norm_num,show ((2:ℚ):ℝ) = 2 by norm_num]
    rfl
  rw [residualLow,lowPending,lowRequest,hs,Sites.Low.required,ite_eq_right (reverse_large rx h).not_ge,
    ite_eq_right Bool.false_ne_true,Sites.Low.needCredit,Rat.cast_add,Rat.cast_add,Rat.cast_add,
    cap,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,exactRate_cast,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl,
    lowMembers,Rat.cast_add,Rat.cast_mul,memberBill_ordered] at h6
  have hm := Grid.sc_le (min_le_right Sites.G
    (Sites.G₂credit + Sites.Pb (exactRate L rx i) (exactLarge L rx i)))
  rw [Rat.cast_add] at hm
  rw [hs] at h2
  rw [show Sites.γ = gamma from rfl] at h3
  rw [hs,savingPair,keptCost]
  have hG := Grid.sc_le (by decide +kernel : Sites.G₂credit ≤ 34/100)
  push_cast at hG
  have hf := mul_nonneg gamma_nn (freeOutput_bounds L i (smallerEnd L i)).1
  have hn : needyCap L i ≤ 0.084 := min_le_left ..
  have hw' := wide_surcharge_bound rx h
  have hh := mul_nonneg gamma_nn ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  linarith only [h1,h2,h3,h4,h5,h6,hm,hG,hf,hn,hw',hh,Paths.Global.improvement_nn L i]

end Reservations.Assembly
#print axioms Reservations.Assembly.kept_sole_price
#print axioms Reservations.Assembly.kept_reverse_price

