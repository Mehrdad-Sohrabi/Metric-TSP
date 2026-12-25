import Reservations.SiteFixedPair
import Reservations.SiteStopHigh
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! At primary high sites with a large mate difference, the direct
contact estimate retains enough to restore the small member. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)
  {a : Fin L.m → ℝ} {C : ChildTrees D}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m}
local notation "𝒵" => fundedRequests L p q t l w

theorem small_restore_price (i : Fin L.m) :
    smallRefund L i ≤ (Sites.T:ℝ)*smallEx L i := by
  have h : (gamma:ℝ)/2 ≤ (Sites.T:ℝ) := by
    exact_mod_cast (by decide +kernel : gamma/2 ≤ Sites.T)
  linarith only [(small_refund_cap L i).1,mul_le_mul_of_nonneg_right h (high_small_nn L i)]

theorem direct_refund (i : Fin L.m) (h0 : highCount L i ≠ 0) :
    upperExtra L rx i + (if charged L rx i then 0 else smallRefund L i) ≤ (gamma:ℝ)*y/2 := by
  by_cases hc : charged L rx i
  · rw [ite_eq_left hc,add_zero]
    exact upperExtra_bound L rx i
  have hz : upperExtra L rx i = 0 := by
    unfold upperExtra
    split
    · rfl
    rename_i hs
    split
    · rfl
    rename_i hl
    refine ite_eq_right ?_
    intro hle
    exact hc (or_iff_not_imp_left.mpr fun h1 =>
      ⟨by omega,fun h => hl h.1⟩)
  rw [hz,zero_add,ite_eq_right hc]
  exact (small_refund_cap L i).2

theorem primary_refund (ha : FarDirections L a) (hw : WitnessDirections L w)
    (hi : highSingle L i) (hs : highSecond L i = false)
    (hp : (L.step i).increase (L.site i) = 0)
    (hd : (L.trial i).z < mateDifference x (L.step i)) :
    contactGap L rx i (w i) + (if charged L rx i then 0 else smallRefund L i)
      ≤ (gamma:ℝ)*a i := by
  have ho : highOutstanding L rx i = 0 := by simp [highOutstanding,hp]
  have hu : ¬usesLarge L rx i := fun h => hd.not_ge h.2.2.2.2.2
  have hg := mul_nonneg gamma_nn (witness_nn L hw i)
  have ha₀ := mul_nonneg gamma_nn (ha i).1
  have pay := first_direct_paid L rx i hi hs hp
  rw [contactGap,residualContact,ho]
  by_cases h0 : highCount L i = 0
  · have hc : ¬charged L rx i := by simp [charged,h0]
    rw [ite_eq_left h0,ite_eq_right hc,largeClaim,ite_eq_right hu]
    have hj := small_restore_price L i
    rcases le_or_gt (L.localPlan (L.site i)).D 0 with hz|hz
    · linarith only [hj,hg,ha₀,pay.1 hz]
    have h : needsFar L i := ⟨hi,hs,hp,hz,h0⟩
    have h₀ := (first_secondary_claim L rx i hi hs).1
    rw [show highCommon L rx i = highJ L i by simp [high_common_eq,hs]] at h₀
    have h₁ := primary_spend L rx i hs hp hz
    rw [ho] at h₁
    linarith only [hj,hg,h₀,h₁,highJ_nonnegative L i hi,(far_payment L ha h).2 hd.le]
  rw [ite_eq_right h0,ite_eq_right hu]
  linarith only [direct_refund L rx i h0,pay.2 (.inr hd),hg,ha₀]

theorem primary_rate_paid (full : ∀ R, (L.localPlan R).Full) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (hi : highSingle L i) (hs : highSecond L i = false)
    (hp : (L.step i).increase (L.site i) = 0) (hn : ¬countFirst L i)
    (positive : 0 < (L.trial i).x) :
    highImprovement L rx i - highReserve L rx i (l i) - highExteriorExtra L i ≤
      activeAmount L rx i := by
  have ht : 0.260 ≤ (L.trial i).z :=
    le_of_not_gt fun h => hn ⟨hi,h.le,hs,by omega⟩
  rcases lt_or_ge (L.trial i).z 0.61 with hz|hz
  · have pay := (through_upper L rx i hi hz.le).2 (.inl ht)
    obtain ⟨a,b⟩ := count_reserve L rx full hl hi
    have off : i ∉ activeSpokes L rx := fun h => hz.not_ge (mem_filter.mp h).2.2.1
    rw [activeAmount,ite_eq_right off]
    linarith only [a,b,pay]
  have u := dense_correction L rx hw full hi positive (l i)
    (fun p => by have := p.2; omega)
  rw [strict_upper_correction L rx hw (full _) hi (lower_false L rx i hz) positive,
    ite_eq_right (fun p => by have := p.1; omega),spokeCharge,
    ite_eq_right (by omega),ite_eq_right (by simp [hs]),add_zero] at u
  have eq := upper_reserve L rx (baseLarge_spec L rx hl) i hz
  rw [baseLarge_eq L rx hl hn] at eq
  rw [eq]
  exact u

theorem count_restoration (h : countFirst L i) (hd : (L.trial i).z < mateDifference x (L.step i)) :
    smallRefund L i ≤ countTail L rx i := by
  have none : ¬usesLarge L rx i := fun hh => hd.not_ge hh.2.2.2.2.2
  rw [countTail,ite_eq_right none]
  split
  · exact small_restore_price L i
  have hy := Grid.sc_le (by decide +kernel : gamma*y/2 ≤ 73/1000)
  push_cast at hy
  have ho : highOutstanding L rx i = 0 := by simp [highOutstanding,highAdditional,h.2.2.1]
  by_cases hp : (L.step i).increase (L.site i) = 0
  · have claim := (first_direct_paid L rx i h.1 h.2.2.1 hp).2 (.inr hd)
    have nn : 0 ≤ highAssignedExtra L rx i := by
      have hz : exactRate L rx i ≤ 1 := by
        apply (Rat.cast_le (K:=ℝ)).mp
        rw [exactRate_cast,Rat.cast_one]
        exact rate_ceiling L i
      have hγ : 0 ≤ Sites.γ := by decide +kernel
      simp only [highAssignedExtra,Sites.High.assignedExtra,h.2.2.1,count_lower L rx h.2.1,
        Bool.false_eq_true,ite_true,ite_false]
      exact Rat.cast_nonneg.mpr (add_nonneg
        (div_nonneg (mul_nonneg hγ (sub_nonneg.mpr hz)) (by norm_num))
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hz)))
    linarith only [claim,nn,(small_refund_cap L i).2]
  have pay := count_secondary_budget L hp
  have he : highCommon L rx i = highJ L i := by simp [high_common_eq,h.2.2.1]
  rw [highSurplus,he,ho]
  linarith only [pay,hy,(small_refund_cap L i).2,(count_J L h).1,Paths.Global.improvement_nn L i]

variable {L rx}
theorem count_full_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (h : countFirst L i) (hd : (L.trial i).z < mateDifference x (L.step i)) :
    actualPrice rx H E a i ≤ 0 := by
  have hi := h.1
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1
  have hu : ¬upperPair L rx i := fun h => hd.not_ge h.2.2.2.2.2
  have u := suppressed_site_net H E ha full hp hq ht hw i
  rw [suppressedRemainder,ite_eq_right hk.not_gt,ite_eq_left hi,residualHigh] at u
  have tail := counted_tail_paid H hl hw a hi hu
  rw [assignedTail,ite_eq_right hu,ite_eq_right h.2.2.2,multiTail,ite_eq_right h.2.2.2] at tail
  have fee : 0 ≤ componentFees L i := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  rw [actualPrice,countedSiteCost,H.net_without_mate ha hu,siteGain,
    ite_eq_right (show ¬lowPairUsed L i from fun h => hk.not_gt h.1),assignedGain,ite_eq_right hu]
  have u₀ := secondSurplus_nn L i
  have u₁ := H.stoppedAt_nonneg rx a i (smallerEnd L i)
  have u₂ := H.stoppedAt_nonneg rx a i (largerEnd L i)
  rw [H.stopped_split]
  by_cases stop : largerEnd L i = (L.step i).U
  · have hb := H.live_stopped rx a i (show geometricStop L (largerEnd L i) by
      rw [stop]; exact tested_stops L i)
    have budget := count_first_funds L rx ha hw full h ((hl i).1 (.inr ⟨h,.inr stop⟩)).1
    have hs := count_restoration L rx h hd
    have live : H.liveRefund a i (smallerEnd L i) ≤ smallRefund L i := H.liveRefund_le _ _ _
    split at tail <;> linarith only [tail,hb,budget,hs,live,u,u₀,u₁,fee,countTail_nonneg L rx full i]
  have small : smallerEnd L i = (L.step i).U := by
    unfold largerEnd at stop
    unfold smallerEnd
    split
    · rfl
    next h => exact (stop (ite_eq_right h)).elim
  have zero := (hl i).2 (fun hh => hh.elim (fun h => hd.not_ge h.2.2.2.2.2)
    (fun h => h.2.elim hd.not_ge stop))
  have w0 := (hw i).2 (fun h => hd.not_ge h.2.2.2)
  have big := H.outgoing_zero i _ ((high_small_pool p q t l w hi).2.1.trans zero) w0
  have inv : H.liveRefund a i (largerEnd L i) = 0 := by
    simp [Selection.liveRefund,big,farPortion,(smaller_ne_larger L i).symm]
  have hs := H.live_stopped rx a i (show geometricStop L (smallerEnd L i) by
    rw [small]; exact tested_stops L i)
  have budget := count_without_large L rx ha hw h hd small
  rw [zero] at u
  split at tail <;> linarith only [tail,hs,inv,budget,u,u₀,u₁,u₂,fee]

theorem primary_full_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (hi : highSingle L i) (hn : ¬countFirst L i)
    (h0 : (L.step i).increase (L.site i) = 0)
    (hd : (L.trial i).z < mateDifference x (L.step i)) (positive : 0 < (L.trial i).x) :
    actualPrice rx H E a i ≤ activeAmount L rx i := by
  have hs : highSecond L i = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hb := (L.localPlan _).branch_strong hx (full _) (L.in_plan i) h
    have hu := (L.localPlan _).sideCredit_primary hx (L.in_plan i) h0
    exact zero_ne_one (hu.symm.trans hb)
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1
  have hu : ¬upperPair L rx i := fun h => hd.not_ge h.2.2.2.2.2
  have u := suppressed_site_net H E ha full hp hq ht hw i
  rw [suppressedRemainder,ite_eq_right hk.not_gt,ite_eq_left hi,residualHigh] at u
  have h := counted_tail_paid H hl hw a hi hu
  have h2 : ¬2 ≤ (L.step i).increase (L.site i) := by omega
  rw [assignedTail,ite_eq_right hu,ite_eq_right h2,
    no_unstopped_large H a hl hw hi hd hn,zero_add,multiTail,ite_eq_right h2] at h
  have pay := primary_refund L rx ha hw hi hs h0 hd
  have v : (if charged L rx i then 0 else H.liveRefund a i (smallerEnd L i)) ≤
      (if charged L rx i then 0 else smallRefund L i) := by
    split
    · exact le_rfl
    exact H.liveRefund_le _ _ _
  rw [actualPrice,countedSiteCost,H.net_without_mate ha hu,siteGain,
    ite_eq_right (show ¬lowPairUsed L i from fun h => hk.not_gt h.1),assignedGain,ite_eq_right hu]
  have fee : componentFees L i = 0 := by simp [componentFees,h0]
  linarith only [u,h,pay,v,fee,primary_rate_paid L rx full hl hw hi hs h0 hn positive,
    assignedSurplus_nn L rx i,secondSurplus_nn L i,H.stoppedRefund_nonneg rx a i]

end Reservations.Assembly
#print axioms Reservations.Assembly.primary_full_price
