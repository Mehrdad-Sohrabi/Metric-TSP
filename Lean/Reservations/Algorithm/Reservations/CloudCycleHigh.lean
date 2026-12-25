import Reservations.RegionalCreditUpper
import Reservations.SiteDenseSecond
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The component fee at upper-rate second-branch sites. -/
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


/-- Large assignments in the principal component leave the full small-member
surplus unspent in addition to the second-branch capacity. -/
theorem strict_second_margin {i : Fin L.m} (full : (L.localPlan (L.site i)).Full)
    (hi : highSingle L i) (hp : 0 < (L.trial i).x) (hc : bothTouched L i) :
    highA L i * Column.theta + (highA L i - (Sites.c:ℝ)) * smallEx L i ≤ highUnused L rx i := by
  let s := L.step i
  let R := L.site i
  let Q := L.localPlan R
  let V := largerEnd L i
  have h := high_pair L i hi
  have hs := L.in_plan i
  have ht := (strict_second_support L full hi hp hc).2
  have hb : (∑ v ∈ Q.largeAssigned s V, R.link V v) ≤ 1+(L.trial i).z+largeEx L i := by
    have hm := sum_le_sum_of_subset_of_nonneg (f := R.link V) ht
      (fun _ _ _ => R.link_nn hx _ _)
    have hu := Q.principal_links hx hs h.right
    have he := (Q.selected s hs).dual h.right
    rw [← (largerEnd_spec L i).2]
    change _ ≤ 1+((L.step i).trial x).z+_
    rw [show ((L.step i).trial x).z = 1 - pairSum x (L.step i).U (L.step i).V -
      ((L.step i).trial x).b from rfl]
    unfold s V R at *
    linarith only [hm,hu,he]
  have hn := Incidence.paperPolicy.nonneg.trans
    (Incidence.paperPolicy.ordered.trans (Incidence.paperPolicy.ordered'.trans h.high))
  have ha := (Incidence.alpha_interval Incidence.paperPolicy.theta_nn
    Incidence.paperPolicy.theta_lt hn h.top).1
  have hcQ := small_price_facts.2.2.2.1
  have hlarge : highLargeInc L i ≤ Incidence.alpha thresholdQ (L.trial i).z *
      (1+(L.trial i).z+largeEx L i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb ha)
    rw [highLargeInc,Q.large_sum hx,mul_sum]
    exact sum_le_sum fun v hv => Q.high_large hx hs h (Q.large_mem hv).1
  have hm : (highM L rx i:ℝ) = 1+(L.trial i).z+(Column.theta:ℝ) := by
    rw [highM,ite_eq_left hc.1,Rat.cast_add,Rat.cast_add,Rat.cast_one,exactRate_cast]
    rfl
  rw [highUnused,hm,← small_add_large]
  unfold highA
  linarith only [mul_le_mul_of_nonneg_left hlarge hcQ]

namespace Discount

/-- Recover a share of the spare at second-branch sites above the spoke cutoff. -/
theorem spare_fee (i : Fin L.m) (h : highSingle L i) (hz : 0.61 ≤ (L.trial i).z)
    (hsnd : highSecond L i = true) :
    (cQ:ℝ)*(available L i - highLargeInc L i) ≤ highUnused L rx i - debit L i - 0.062563 := by
  have ha := alpha_low L rx i hz
  have hQ : (0:ℝ) ≤ cQ := by norm_num [Column.cQ]
  have hA : 0.89*(cQ:ℝ) ≤ highA L i := by
    rw [highA,mul_comm (cQ:ℝ)]
    exact mul_le_mul_of_nonneg_right ha hQ
  have hs : smallEx L i ≤ 0.283 := by
    have hh := (high_pair L i h).small
    rw [(smallerEnd_spec L i).2] at hh
    exact hh.trans (show (y:ℝ) ≤ 0.283 by norm_num [Column.y])
  have hc := (mul_le_mul_of_nonneg_right (highA_min L i h) (high_small_nn L i)).trans
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ highA L i by linarith only [hA,hQ]))
  have hθ : (0:ℝ) ≤ Column.theta := by norm_num [Column.theta]
  have hb : ((gamma:ℝ)+0.03)*Column.theta+0.48*(1-(L.trial i).z) + 0.062563 ≤ highA L i * (Column.theta:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hA hθ)
    norm_num [Column.gamma,Column.J,Column.p,Column.mu,Column.rho,Column.t,Column.theta,Column.cQ]
    linarith only [hz]
  have hm : (highM L rx i:ℝ) = 1+(L.trial i).z + if highSecond L i then (Column.theta:ℝ) else 0 := by
    rw [highM,Rat.cast_add,Rat.cast_add,Rat.cast_one,exactRate_cast,
      apply_ite (fun z : ℚ => (z:ℝ)),Rat.cast_zero]
    rfl
  rw [highUnused,hm,available,debit]
  simp only [hsnd,ite_true]
  unfold highA at hb hc ⊢
  linarith only [hb,hc]

theorem selected_line_fee (i : Fin L.m) (h : highSingle L i) (full : (L.localPlan (L.site i)).Full)
    (hz : 0.61 ≤ (L.trial i).z) (pos : 0 < spokeSaving L rx i)
    (hp : 0 < (L.trial i).x) (hc : bothTouched L i) :
    L.price i * (highImprovement L rx i - highUnused L rx i + spokeCharge L rx i + 0.062563) ≤
      Spokes.s7 L (L.price i) (highLargeInc L) i := by
  let diff := highUnused L rx i - min (highUnused L rx i) (debit L i) - 0.062563
  have bound : (cQ:ℝ)*(available L i - highLargeInc L i) ≤ diff :=
    (spare_fee L rx i h hz hc.1).trans
      (sub_le_sub (sub_le_sub_left (min_le_right _ _) _) le_rfl)
  have free : 0 ≤ diff := by
    have hQ : (0:ℝ) ≤ cQ := by norm_num [Column.cQ]
    have hA : 0.89*(cQ:ℝ) ≤ highA L i := by
      rw [highA,mul_comm (cQ:ℝ)]
      exact mul_le_mul_of_nonneg_right (alpha_low L rx i hz) hQ
    have hb : ((gamma:ℝ)+0.03)*Column.theta+0.48*(1-(L.trial i).z) + 0.062563 ≤
        highA L i * (Column.theta:ℝ) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hA (show (0:ℝ) ≤ Column.theta from Incidence.paperPolicy.theta_nn))
      norm_num [Column.gamma,Column.J,Column.p,Column.mu,Column.rho,Column.t,Column.theta,Column.cQ]
      linarith only [hz]
    have hd : debit L i = ((gamma:ℝ)+0.03)*Column.theta+0.48*(1-(L.trial i).z) := by rw [debit,ite_eq_left hc.1]
    have hu := strict_second_unused L rx full h hp hc
    unfold diff
    linarith only [hb,hd,hu,min_le_right (highUnused L rx i) (debit L i)]
  have credit := basic_price hz pos (spokeSaving_eq L rx i).le free bound
  unfold diff at credit
  rw [omitted_term]
  apply mul_le_mul_of_nonneg_left _ (sitePrice_nonneg L i)
  linarith only [credit,charge_bound L rx i h full hz,spokeSaving_eq L rx i,line_estimate L rx i hz]

end Discount

private theorem lower_half_saving {z E : ℚ} (hz : 0.5 ≤ z) :
    Sites.improvement true z E ≤ -0.1 := by
  have h₁ := le_max_left (0:ℚ) (2-E)
  have h₂ := le_max_left (0:ℚ) (E-2)
  have hf : Sites.fH ≤ 0.2455 := by decide +kernel
  simp only [Sites.improvement,ite_true,Sites.posPart]
  linarith only [hz,hf,h₁,h₂]

/-- At an upper-rate site missing an outside contact the unused incidence
payment covers the small refund by itself. Otherwise the stronger
principal-component bound covers it up to the active-spoke exception. -/
theorem second_direct_envelope (full : ∀ R, (L.localPlan R).Full)
    (hw : WitnessDirections L w) (hi : highSingle L i) (hp : 0 < (L.trial i).x)
    (h₁ : (L.step i).increase (L.site i) = 1) (hs : highSecond L i = true)
    (h3 : 3 ≤ highCount L i) (hz : 0.5 ≤ (L.trial i).z)
    (off : ¬(i ∈ activeSpokes L rx ∧ bothTouched L i)) :
    (gamma:ℝ)*smallEx L i/2 + contactGap L rx i (w i) +
      highImprovement L rx i - highUnused L rx i ≤ activeAmount L rx i := by
  have hn : ¬usesLarge L rx i := fun h => Bool.false_ne_true (h.2.2.1.symm.trans hs)
  have hk : highCount L i ≠ 0 := by omega
  have hg := mul_nonneg gamma_nn (witness_nn L hw i)
  have hr := mul_le_mul_of_nonneg_left (high_small_bound L i) gamma_nn
  have hu := highUnused_nn L rx i hi (full _)
  have h0 := highSurplus_nn L rx i (full _)
  cases hl : highLower L rx i with
  | true =>
    have hnc : i ∉ activeSpokes L rx := fun h =>
      Bool.false_ne_true ((lower_false L rx i (mem_filter.mp h).2.2.1).symm.trans hl)
    have hq : 0.5 ≤ exactRate L rx i := by
      apply (Rat.cast_le (K:=ℝ)).mp
      rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num]
      exact hz
    have hv := Grid.sc_le (lower_half_saving
      (E:=exactSmall L rx i + exactLarge L rx i) hq)
    rw [show ((-0.1:ℚ):ℝ) = -0.1 by norm_num] at hv
    have hb := Grid.sc_le (by decide +kernel : gamma*y/2 ≤ 1/10)
    push_cast at hb
    rw [activeAmount,ite_eq_right hnc,contactGap,residualContact,ite_eq_right hk,ite_eq_right hn,
      highAssignedExtra,Sites.High.assignedExtra,upperExtra,highOutstanding,
      ite_eq_left h₁,highAdditional,highImprovement]
    simp only [hs,hl,ite_true,Rat.cast_zero]
    linarith only [hg,hr,hu,h0,hv,hb]
  | false =>
    have cost : contactGap L rx i (w i) =
        ((gamma:ℝ)+Sites.σ)*Column.theta + highJ3 L i - highSurplus L rx i - (gamma:ℝ)*w i := by
      rw [contactGap,residualContact,ite_eq_right hk,ite_eq_right hn,
        highAssignedExtra,Sites.High.assignedExtra,upperExtra,highOutstanding,
        ite_eq_left h₁,highAdditional]
      simp only [hs,hl,ite_true,Bool.false_eq_true,ite_false,Rat.cast_mul,Rat.cast_add,
        show Sites.γ = gamma from rfl,show Sites.θ = Column.theta from rfl,add_zero]
    by_cases hm : MissesSide (L.site i) (L.step i)
    · have hc := (L.localPlan _).branch_strong hx (full _) (L.in_plan i) hs
      have he := (L.localPlan _).missing_funds hx (L.in_plan i) hc hm
      change (Sites.Bplus:ℝ) + (((L.step i).increase (L.site i):ℝ)-1)*(Column.R:ℝ) +
        (Column.d:ℝ)*Column.theta ≤ siteY L L.sideCredit i at he
      rw [h₁,Nat.cast_one] at he
      have paid : (gamma:ℝ)*smallEx L i/2 + contactGap L rx i (w i) ≤ 0 := by
        have hcost := Grid.sc_le (by decide +kernel :
          (gamma+Sites.σ)*Column.theta+gamma*y/2+48/100/2 ≤ Column.d*Column.theta)
        push_cast at hcost
        have hj : highJ3 L i ≤ 0.48*(1-(L.trial i).z) := min_le_left ..
        rw [cost,highSurplus,high_common_eq,ite_eq_left hs,highOutstanding,ite_eq_left h₁,
          componentFees,h₁,Nat.cast_one]
        linarith only [he,hcost,hj,hz,hg,hr,Paths.Global.improvement_nn L i]
      rw [activeAmount]
      split
      · have h2 : ¬ 2 ≤ (L.step i).increase (L.site i) := by omega
        have hlim : 0 ≤ largeLimit L i := by
          unfold largeLimit
          exact add_nonneg (by norm_num [Column.theta,Column.gamma,Column.J,Column.p,
            Column.mu,Column.rho,Column.t])
            (mul_nonneg (by norm_num) (sub_nonneg.mpr (rate_ceiling L i)))
        rw [spokeCharge,ite_eq_right h2,ite_eq_left hs]
        linarith only [paid,le_min hu hlim]
      next hnc => linarith only [paid,hu,inactive_upper L rx hi hl hnc]
    have ht : bothTouched L i := ⟨hs,h₁,hm⟩
    have hnc : i ∉ activeSpokes L rx := fun h => off ⟨h,ht⟩
    have ha := Grid.sc_le (by decide +kernel : Sites.c + gamma/2 ≤ cQ*Sites.α 0.5)
    rw [Rat.cast_add,Rat.cast_div,Rat.cast_mul,show ((2:ℚ):ℝ) = 2 by norm_num] at ha
    have hd := mul_le_mul_of_nonneg_right (ha.trans (second_half_rate L rx hl)) (high_small_nn L i)
    have hh := (second_half_cost L rx hl).trans (min_le_left _ _)
    rw [activeAmount,ite_eq_right hnc]
    linarith only [cost,h0,hg,hd,hh,inactive_upper L rx hi hl hnc,
      strict_second_margin L rx (full _) hi hp ht]

variable {L rx}

theorem second_fee_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (_secondary : SecondaryPaid L rx w) (positive : ∀ i, 0 < (L.trial i).x)
    (hi : highSingle L i) (hd : (L.trial i).z < mateDifference x (L.step i))
    (h₁ : (L.step i).increase (L.site i) = 1) (hs : highSecond L i = true)
    (h3 : 3 ≤ highCount L i) (hz : 0.5 ≤ (L.trial i).z)
    (off : ¬(i ∈ activeSpokes L rx ∧ bothTouched L i)) :
    actualPrice rx H E a i + 0.062563*((L.step i).increase (L.site i):ℝ) ≤ activeAmount L rx i := by
  have hn : ¬countFirst L i := fun h => Bool.false_ne_true (h.2.2.1.symm.trans hs)
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1
  have hu : ¬upperPair L rx i := fun h => hd.not_ge h.2.2.2.2.2
  have u := suppressed_site_net H E ha full hp hq ht hw i
  rw [suppressedRemainder,ite_eq_right hk.not_gt,ite_eq_left hi,residualHigh] at u
  have h := counted_tail_paid H hl hw a hi hu
  have h2 : ¬2 ≤ (L.step i).increase (L.site i) := by omega
  rw [assignedTail,ite_eq_right hu,ite_eq_right h2,
    no_unstopped_large H a hl hw hi hd hn,zero_add,multiTail,ite_eq_right h2] at h
  have pay := second_direct_envelope L rx full hw hi (positive i) h₁ hs h3 hz off
  have v : (if charged L rx i then 0 else H.liveRefund a i (smallerEnd L i)) ≤
      (gamma:ℝ)*smallEx L i/2 := by
    split
    · exact div_nonneg (mul_nonneg gamma_nn (high_small_nn L i)) (by norm_num)
    exact (H.liveRefund_le _ _ _).trans (small_refund_cap L i).1
  have hl0 : ¬usesLarge L rx i := fun h => hd.not_ge h.2.2.2.2.2
  have hz0 := (hl i).2 (fun hh => hh.elim hl0 (fun h => hn h.1))
  have reserve : highReserve L rx i (l i) = highUnused L rx i := by
    rw [highReserve,largeClaim,ite_eq_right hl0,hz0,mul_zero,add_zero,sub_zero]
  rw [actualPrice,countedSiteCost,H.net_without_mate ha hu,siteGain,
    ite_eq_right (show ¬lowPairUsed L i from fun h => hk.not_gt h.1),assignedGain,ite_eq_right hu]
  have hf : componentFees L i = 0.073 := by rw [componentFees,h₁,Nat.cast_one,mul_one]
  rw [h₁,Nat.cast_one]
  linarith only [u,h,pay,v,hf,reserve,(count_reserve L rx full hl hi).2,
    mul_nonneg gamma_nn (ha i).1,assignedSurplus_nn L rx i,secondSurplus_nn L i,
    H.stoppedRefund_nonneg rx a i]

end Reservations.Assembly
#print axioms Reservations.Assembly.Discount.selected_line_fee
#print axioms Reservations.Assembly.second_fee_price
