import Reservations.SpokeAdvanceEarlyLayers
import Reservations.CloudKruskalFeeSolo
import Reservations.CloudKruskalFeeSelected
import Reservations.CloudKruskalFeeTwo
import Reservations.RegionalCreditExact
import Reservations.SiteNextReserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Payment for additional components at the closed, low and two-small sites -/
noncomputable section
namespace Reservations.Manuscript.Sparse
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Finset Classical Grid Bands.Schedules
open Discount.Cutoff Discount Column Bands.Region.Schedule
set_option maxHeartbeats 3400000
set_option maxRecDepth 10800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m}
  {rx : RationalData x} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {far : Fin L.m → ℝ}
  {H : (fundedRequests L p q t l w).Selection}

local notation "𝕔" => countedSiteCost L rx p q t l

theorem non_high_margin (noHi : ¬ highSingle L i) :
    siteMargin L (𝕔) i = allSiteCost L rx p q t i - (siteCharge L L.sideCredit i + memberBill L i) := by
  have no : ¬ usesLarge L rx i := fun h => noHi h.1
  simp only [siteMargin,countedSiteCost,discountedSiteCost,siteReturn,lowerNetSiteCost,
    assignedSurplus,secondSurplus,noHi,no,false_and,ite_false,sub_zero]
  ring

theorem fee_low (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full)
    (net : ∀ i, siteCharge L L.sideCredit i + memberBill L i -
      Paths.Global.improvement L i ≤ (𝕔) i)
    (covered : ∀ i, pay i + 18.55 * Early.funds L i + sideReceipt L i +
      L.price i * siteMargin L (𝕔) i ≤ netBill rx H far W i)
    (hq : LowDirections L rx q) (hi : ¬L.Principal i) (hz : (L.trial i).z < (k0:ℝ)) :
    pay i + 14.55 * shareAt W i + 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) ≤ 0 := by
  have pos := sitePrice_nonneg L i
  have nn := mul_nonneg pos (Nat.cast_nonneg (α:=ℝ) ((L.step i).increase (L.site i)))
  have hs : 0 ≤ siteMargin L (𝕔) i := sub_nonneg.mpr (net i)
  have h := covered i
  rw [netBill,finalBill] at h
  have share := share_nn hc hT W i
  have sup := spendable_nn W hc hT i
  have early := Early.funds_nn L i
  have receipt := side_receipt_nn L i
  have mar := mul_nonneg pos hs
  by_cases h1 : lowPairUsed L i
  · have notFar : ¬farClass L i := fun t => hi (direct_off L t.1.2.1).1
    rw [ite_eq_left h1,farDue,ite_eq_right notFar,componentFees] at h
    linarith only [h,nn,early,receipt,mar,share,mul_le_mul_of_nonneg_left
      (min_le_left (0:ℝ) (connectorDue L i)) pos,funds_nonneg W hc hT i,
      mul_nonneg pos (fixedSurplus_nn W i)]
  rw [ite_eq_right h1,caseBill,ite_eq_left hz,ite_eq_right h1] at h
  by_cases h2 : singleAssigned L i
  · rw [ite_eq_left h2,componentFees] at h
    linarith only [h,nn,early,receipt,mar,share,sup]
  rw [ite_eq_right h2] at h
  by_cases h3 : selectedOpen L i
  · rw [ite_eq_left h3,sideReceipt] at h
    have hm : twoNeedy L i → 0.00535 ≤ siteMargin L (𝕔) i := by
      intro ht
      have noHi : ¬ highSingle L i :=
        fun u => hz.not_ge (Incidence.paperPolicy.ordered'.trans u.1)
      rw [non_high_margin noHi,allSiteCost,ite_eq_left hz]
      have a : smallAssigned L i = false := by
        rw [smallAssigned,smallerEnd]
        split
        · exact ht.1
        · exact ht.2
      have b : largeAssigned L i = false := by
        rw [Assembly.largeAssigned,largerEnd]
        split
        · exact ht.2
        · exact ht.1
      exact le_sub_iff_add_le.mpr (low_row_needy hq hz h3.2 a b)
    have f := mul_le_mul_of_nonneg_left (selected_side_fee rx (full _) h3 hi hs hm) pos
    linarith only [h,early,share,sup,f]
  rw [ite_eq_right h3] at h
  by_cases h4 : soleOpen L i
  · rw [ite_eq_left h4] at h
    have f := mul_le_mul_of_nonneg_left (sole_side_fee rx (full _) h4) pos
    linarith only [h,early,receipt,mar,share,sup,f]
  rw [ite_eq_right h4] at h
  have rev : soleReverse L i := by
    by_cases z : largeEx L i ≤ (y:ℝ)
    · have hp : ¬lowOpen L i := fun t => h3 ⟨t,z⟩
      exact (h1 ⟨hz,z,Bool.eq_true_of_not_eq_false (fun e => hp ⟨hz,.inl e⟩),
        Bool.eq_true_of_not_eq_false (fun e => hp ⟨hz,.inr e⟩)⟩).elim
    have hh := lt_of_not_ge z
    have hb : largeAssigned L i = true := Bool.eq_true_of_not_eq_false (fun e => h4 ⟨hz,hh,e⟩)
    exact ⟨hz,hh,Bool.eq_false_iff.mpr (fun e => h2 ⟨hz,hh,e,hb⟩),hb⟩
  have f := mul_le_mul_of_nonneg_left (reverse_side_fee rx (full _) rev hi) pos
  linarith only [h,early,receipt,mar,share,sup,f]

theorem fee_upper_margin (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (covered : ∀ i, pay i + 18.55 * Early.funds L i + sideReceipt L i +
      L.price i * siteMargin L (𝕔) i ≤ netBill rx H far W i)
    (hk : (k0:ℝ) ≤ (L.trial i).z)
    (h : upperDue rx H far i + 0.062563*((L.step i).increase (L.site i):ℝ) ≤
      siteMargin L (𝕔) i) :
    pay i + 14.55 * shareAt W i + 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) ≤ 0 := by
  have hh := covered i
  have h1 : ¬lowPairUsed L i := fun t => hk.not_gt t.1
  rw [netBill,finalBill,ite_eq_right h1,caseBill,ite_eq_right hk.not_gt] at hh
  have hf := mul_le_mul_of_nonneg_left h (sitePrice_nonneg L i)
  split at hh <;> linarith only [hf,hh,Early.funds_nn L i,side_receipt_nn L i,share_nn hc hT W i,
    spendable_nn W hc hT i]

theorem fee_two_small (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full)
    (covered : ∀ i, pay i + 18.55 * Early.funds L i + sideReceipt L i +
      L.price i * siteMargin L (𝕔) i ≤ netBill rx H far W i)
    (hi : ¬L.Principal i) (hz : (fH:ℝ) ≤ (L.trial i).z) (hy : largeEx L i ≤ (y:ℝ)) :
    pay i + 14.55 * shareAt W i + 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) ≤ 0 := by
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hz
  have noHi : ¬ highSingle L i := fun u => hy.not_gt u.2
  have ab := max_le_iff.mp hy
  have h := twoSmall_site_fee L i hi (full _) hz ab.1 ab.2
  apply fee_upper_margin hc hT covered hk
  rw [upperDue,ite_eq_right noHi,non_high_margin noHi,allSiteCost,ite_eq_right hk.not_gt,
    ite_eq_right hz.not_gt,ite_eq_right hy.not_gt]
  rw [componentFees] at h
  linarith only [h,Nat.cast_nonneg (α:=ℝ) ((L.step i).increase (L.site i))]

theorem fee_high_direct (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (net : ∀ i, siteCharge L L.sideCredit i + memberBill L i -
      Paths.Global.improvement L i ≤ (𝕔) i)
    (covered : ∀ i, pay i + 18.55 * Early.funds L i + sideReceipt L i +
      L.price i * siteMargin L (𝕔) i ≤ netBill rx H far W i)
    (hi : highSingle L i)
    (hd : mateDifference x (L.step i) ≤ (L.trial i).z ∨ 2 ≤ (L.step i).increase (L.site i)) :
    pay i + 14.55 * shareAt W i + 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) ≤ 0 := by
  apply fee_upper_margin hc hT covered (Incidence.paperPolicy.ordered'.trans hi.1)
  rw [upperDue,ite_eq_left hi,ite_eq_left hd,componentFees]
  refine le_trans ?_ (show 0 ≤ siteMargin L (𝕔) i from sub_nonneg.mpr (net i))
  linarith only [Nat.cast_nonneg (α:=ℝ) ((L.step i).increase (L.site i))]

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.fee_low
#print axioms Reservations.Manuscript.Sparse.fee_two_small
#print axioms Reservations.Manuscript.Sparse.fee_high_direct

