import Reservations.CloudAcyclicMarginV
import Reservations.SiteHighLarge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A large mate supplies additional unspent allowance through the missing
principal contacts. -/
noncomputable section
namespace Reservations.Assembly.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Bands.Schedules Laminar Column
open Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {C : ChildTrees D} {i : Fin L.m} {g : ℝ}

theorem first_unused (rx : RationalData x) (hi : highSingle L i)
    (hf : highSecond L i = false) (hv : large L i) :
    highA L i * mateDifference x (L.step i) ≤ highUnused L rx i := by
  let s := L.step i
  let R := L.site i
  let Q := L.localPlan R
  let V := largerEnd L i
  have h := high_pair L i hi
  have hs := L.in_plan i
  have ht : Q.highPositive s ⊆ s.C := by
    by_contra hn
    have hh : highSecond L i = true := decide_eq_true hn
    exact Bool.false_ne_true (hf.symm.trans hh)
  have hb : (∑ v ∈ Q.highPositive s, R.link V v) ≤
      1+(L.trial i).z+largeEx L i - mateDifference x (L.step i) := by
    have hm := sum_le_sum_of_subset_of_nonneg (f := R.link V) ht
      (fun _ _ _ => R.link_nn hx _ _)
    have hu := Q.principal_links hx hs h.right
    have he : cutSum x V-2 = largeEx L i := (largerEnd_spec L i).2
    change V = (L.step i).V at hv
    change (∑ v ∈ s.C, R.link V v) ≤ pairSum x V (s.C.biUnion id) at hu
    rw [← he,hv,mateDifference] 
    rw [hv] at hm hu
    have hz : (L.trial i).z = 1-pairSum x s.U s.V - (s.trial x).b := rfl
    dsimp only [s] at hm hu hz ⊢
    linarith only [hm,hu,hz]
  have hn := paperPolicy.nonneg.trans
    (paperPolicy.ordered.trans (paperPolicy.ordered'.trans h.high))
  have ha := (alpha_interval paperPolicy.theta_nn paperPolicy.theta_lt hn h.top).1
  have hlarge : highLargeInc L i ≤ Incidence.alpha thresholdQ (L.trial i).z *
      (1+(L.trial i).z+largeEx L i - mateDifference x (L.step i)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb ha)
    rw [highLargeInc,largeTotal,mul_sum]
    exact sum_le_sum fun v h => Q.high_large hx hs (high_pair L i hi) (mem_filter.mp h).1
  have hm : (highM L rx i:ℝ) = 1+(L.trial i).z := by
    simp [highM,hf,exactRate_cast]
  have hh := mul_le_mul_of_nonneg_right (highA_min L i hi) (high_small_nn L i)
  rw [highUnused,hm,← small_add_large]
  unfold highA at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left hlarge (by norm_num [Column.cQ] : (0:ℝ) ≤ cQ)]

theorem unused_upper (hl : highLower L rx i = false) :
    0.62 ≤ highA L i := by
  have hz := Grid.sc_le (le_of_not_ge (of_decide_eq_false hl : ¬ exactRate L rx i ≤ 0.5))
  rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num] at hz
  have hb := sc_le (by decide +kernel : 62/100 ≤ Column.cQ*Sites.α 0.5)
  rw [Rat.cast_mul,high_alpha_cast (by decide +kernel : (0.5:ℚ) ≤ 1),
    show ((0.5:ℚ):ℝ) = 0.5 by norm_num,
    show (((62/100):ℚ):ℝ) = 0.62 by norm_num] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [Column.cQ] : (0:ℝ) ≤ cQ))
  rcases (rate_ceiling L i).eq_or_lt with he|he
  · rw [he,alpha_above paperPolicy.theta_lt (sub_le_self _ paperPolicy.theta_nn) le_rfl]
    exact (alpha_interval paperPolicy.theta_nn
      paperPolicy.theta_lt (by norm_num) (by norm_num : (0.5:ℝ) ≤ 1)).2
  exact alpha_below_mono (by norm_num) he hz

theorem zero_primary (full : (L.localPlan (L.site i)).Full) (rx : RationalData x)
    (hi : highSingle L i) (hf : highSecond L i = false)
    (hd : (L.trial i).z < mateDifference x (L.step i))
    (hm : silent L i) (he : eligible L C i g) (hp : (L.step i).increase (L.site i) = 0)
    (hD : (L.localPlan (L.site i)).D ≤ 0) :
    need L rx i + (gamma:ℝ)*g ≤ funds L i + allowance L rx i := by
  have hq := (L.localPlan _).primary_pay hx (L.in_plan i) hp
  rw [ite_eq_right hD.not_gt] at hq
  have h₀ : (1.34:ℝ) ≤ paperRates.Bp := by
    have h := sc_le (by decide +kernel : 134/100 ≤ 2 * (Column.d - Column.mu*Column.gamma) -
      (2 * (Column.mu * Column.gamma) + max (2 * Column.share) (Column.rho / Column.v)) * Column.theta)
    simp only [paperRates,Rates.Bp]
    push_cast at h ⊢
    linarith only [h]
  have hb : 1.34 ≤ funds L i := by
    rw [funds,componentFees,hp,Nat.cast_zero,mul_zero,sub_zero]
    refine le_trans ?_ (le_add_of_nonneg_right (Paths.Global.improvement_nn L i))
    refine h₀.trans (le_trans ?_ hq)
    have h₁ := mul_nonneg paperRates.b₁_nn ((L.localPlan _).high_bounds hx (L.in_plan i)).1
    have h₂ := mul_nonneg paper_secondary_rates.2.2.2.2.2.2.1
      (((L.localPlan _).selected _ (L.in_plan i)).site_terms hx).2.1
    linarith only [h₁,h₂]
  by_cases hv : large L i
  swap
  · have ha := (margin full hi rx).1
    simp [penalty,hp] at ha
    linarith only [hb,ha,first_paid_small rx hi hf hd hm he hv]
  have hu := first_unused rx hi hf hv
  have hc := first_charge rx hi hf hd
  have hg := mul_le_mul_of_nonneg_right rates.2.1 he.1
  have hn : 0 ≤ (L.trial i).z := Incidence.paperPolicy.nonneg.trans (L.valid i).2.2.2
  have hm' := (L.localPlan _).mateDifference_nn (L.in_plan i)
  cases hl : highLower L rx i with
  | false =>
    have hr := mul_le_mul_of_nonneg_right (unused_upper hl) hm'
    linarith only [hb,hu,hc,hg,hn,he.2.2.1,he.1,hr,main_margin full hi hp hl]
  | true =>
    have hr := mul_le_mul_of_nonneg_right (rates.2.2.2.2.2.2.1.trans (highA_min L i hi)) hm'
    rw [lower_margin hl]
    linarith only [hb,hu,hc,hg,hn,he.2.2.1,hr,excess_cost he,(low_delta hi hl).2.1,he.1]

end Reservations.Assembly.Mate
