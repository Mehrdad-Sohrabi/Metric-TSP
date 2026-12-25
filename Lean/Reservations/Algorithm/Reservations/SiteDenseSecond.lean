import Reservations.SiteCountSecond
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Positive pair mass eliminates the exceptional equality in the second branch

In the competing trial through an outside neighbour, the principal
component contains the previous principal component and the partner.
For positive original pair mass this gives a strictly larger rate.
Thus every outside neighbour of the first member and the first
member itself must be large when both members touch C₁. Positive
charges have a small receiving vertex, so no large assignment enters C₁.
-/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Residual Exposure
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {s : Step n}
  {A F : Piece n}

theorem Available.off_strict (h : s.Available R) (hx : x ∈ subtourLP n)
    (hm : s.Maximal R) (hb : (s.trial x).b ≤ Incidence.paperPolicy.θ)
    (hz : Incidence.paperPolicy.fH ≤ (s.trial x).z) (hpos : 0 < (s.trial x).x)
    (h1 : s.increase R = 1)
    (ha : A ∈ s.rest) (hna : A ∉ s.C) (he : R.graph.Adj s.U A)
    (hf : F ∈ s.rest) (hnf : F ∉ s.C) (hek : R.graph.Adj s.V F) :
    Incidence.paperPolicy.y < cutSum x s.U - 2 ∧ Incidence.paperPolicy.y < cutSum x A - 2 := by
  have ht := h.alternate_avail ha he (h.alternate_reach h1 ha hna he hf hnf hek)
  have hk := h.alternate_price hx ha hna ht
  have hp : 0 ≤ ((s.contactStep R A).trial x).x := pairSum_nonneg hx.1 _ _
  have hl : ((s.contactStep R A).trial x).b ≤ Incidence.paperPolicy.θ := by
    linarith only [hb,hp,hk]
  have hrate : (s.trial x).z < ((s.contactStep R A).trial x).z := by
    unfold Incidence.Trial.z
    linarith only [hk,hpos]
  have hsmall : ¬ (((s.contactStep R A).trial x).left ≤ Incidence.paperPolicy.y ∨
      ((s.contactStep R A).trial x).right ≤ Incidence.paperPolicy.y) := by
    intro hsm
    have hq := (Incidence.paperPolicy.threshold_le_fH ((s.contactStep R A).trial x).large).trans
      (hz.trans hrate.le)
    exact hrate.not_ge (hm (s.contactStep R A) rfl ht ⟨hsm,hl,hq⟩)
  exact ⟨lt_of_not_ge fun hu => hsmall (.inl hu),lt_of_not_ge fun hv => hsmall (.inr hv)⟩

end Reservations.Bands.Region.Step

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2900000
set_option maxRecDepth 6900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem strict_second_support {i : Fin L.m} (full : (L.localPlan (L.site i)).Full)
    (hi : highSingle L i) (hp : 0 < (L.trial i).x) (hc : bothTouched L i) :
    highCount L i ≠ 0 ∧
      (L.localPlan (L.site i)).largeAssigned (L.step i) (largerEnd L i) ⊆ (L.step i).C := by
  let s := L.step i
  let R := L.site i
  let Q := L.localPlan R
  have hs := L.in_plan i
  have h := L.avail i
  have hmax := (L.step_chosen full).maximal_of_not_preferred (fun h => hi.2.not_ge h.1)
  have hh := hc.2.2
  unfold MissesSide at hh
  push Not at hh
  obtain ⟨A,ha,he,hna⟩ := hh s.U (mem_insert_self _ _)
  obtain ⟨F,hf,hek,hnf⟩ := hh s.V (mem_insert_of_mem (mem_singleton_self _))
  have ht := h.off_strict hx hmax (L.selected i).eligible.2.1 hi.1 hp hc.2.1 ha hna he hf hnf hek
  have hu : largerEnd L i = s.U := by
    rw [largerEnd]
    split
    next hh =>
      have hs := (L.selected i).eligible.1
      have hsmall : (L.trial i).left ≤ (y:ℝ) := hs.elim id (fun hv => hh.trans hv)
      exact (ht.1.not_ge hsmall).elim
    rfl
  have free (v) (hv : v ∈ Q.highPositive s) (hnv : v ∉ s.C) :
      Q.largeRise s (largerEnd L i) v ≤ 0 := by
    have hcon := (mem_filter.mp hv).1
    have hf' := (mem_filter.mp hcon).1
    have hy : cutSum x v-2 ≤ Incidence.paperPolicy.y := (mem_filter.mp hcon).2.2.2.2.1
    have hn' : ¬R.graph.Adj s.U v := fun hadj =>
      (h.off_strict hx hmax (L.selected i).eligible.2.1 hi.1 hp hc.2.1
        (Q.after _ hs hf') hnv hadj hf hnf hek).2.not_ge hy
    refine (Q.high_large hx hs (high_pair L i hi) hcon).trans_eq ?_
    rw [hu,R.link_zero hn',mul_zero]
  have hn : ¬ Q.highPositive s ⊆ s.C := of_decide_eq_true hc.1
  obtain ⟨v,hv,hnv⟩ := not_subset.mp hn
  have hsmall : 0 < Q.smallRise s (largerEnd L i) v :=
    sub_pos.mpr ((free v hv hnv).trans_lt (mem_filter.mp hv).2)
  refine ⟨Nat.ne_of_gt (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hsmall⟩⟩),?_⟩
  intro u hu'
  obtain ⟨hv',hpos⟩ := mem_filter.mp hu'
  exact of_not_not fun hno => hpos.not_ge (free u hv' hno)

theorem strict_second_unused {i : Fin L.m} (full : (L.localPlan (L.site i)).Full)
    (hi : highSingle L i) (hp : 0 < (L.trial i).x) (hc : bothTouched L i) :
    highA L i * Column.theta ≤ highUnused L rx i := by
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
  have hh := mul_le_mul_of_nonneg_right (highA_min L i hi) (high_small_nn L i)
  rw [highUnused,hm,← small_add_large]
  unfold highA at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left hlarge hcQ]

end Reservations.Assembly
