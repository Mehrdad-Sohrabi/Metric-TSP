import Reservations.SiteHighSettlement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # An absent nonprincipal contact pays dθ in the second branch (§12)

If either member misses every nonprincipal interval neighbor, its lost
capacity is at least b. This is precisely the one-component test when
there is a unique nonprincipal component.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence
set_option maxHeartbeats 2100000
set_option maxRecDepth 6600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

def MissesSide (R : Region d) (s : Step n) : Prop :=
  ∃ U ∈ s.ends, ∀ V ∈ s.rest, R.graph.Adj U V → V ∈ s.C

theorem missing_deficit (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hn : s.increase R ≠ 0) (hm : MissesSide R s) :
    (s.trial x).b ≤ q.deficit s - q.allocated s := by
  obtain ⟨U,hu,hh⟩ := hm
  have hc := q.selected s hs
  have ha := q.allocation_with_final hx hs
  have hh' : (∑ B ∈ s.rest, R.link U B) ≤ pairSum x U (s.C.biUnion id) := by
    refine le_trans ?_ (q.principal_links hx hs hu)
    exact (sum_subset hc.toAvailable.C_sub (fun V hv hn =>
      R.link_zero (fun hed => hn (hh _ hv hed)))).symm.le
  have hd := hc.dual hu
  have he := (hc.site_terms hx).2.2
  rw [deficit,ite_eq_right hn]
  unfold future load at ha
  rw [sum_add_distrib] at ha
  rcases mem_insert.mp hu with hu|hu
  · subst U
    have hv : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
    linarith only [ha,hd,he,hh',q.room hx hs hv,R.outer_nn hx s.V,q.prior_nn hx s s.V]
  rw [mem_singleton.mp hu] at hd hh'
  have hv : s.U ∈ s.ends := mem_insert_self ..
  linarith only [ha,hd,he,hh',q.room hx hs hv,R.outer_nn hx s.U,q.prior_nn hx s s.U]

theorem missing_funds (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hh : q.sideCredit s = 1) (hm : MissesSide R s) :
    (Sites.Bplus:ℝ) + ((s.increase R:ℝ)-1)*paperRates.R + paperRates.d*paperRates.θ ≤
      q.incidencePay hx s := by
  have hn : s.increase R ≠ 0 := fun he =>
    zero_ne_one ((q.sideCredit_primary hx hs he).symm.trans hh)
  obtain ⟨hR,hd,hω,_⟩ := paper_secondary_rates
  have h0 : 0 ≤ paperRates.d := by linarith only [hR,hd]
  have h1 := mul_le_mul_of_nonneg_left (q.missing_deficit hx hs hn hm) h0
  have h2 := q.strong_budget hx hs hh
  have h3 := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  have hb : (s.trial x).b ≤ paperRates.θ := (q.selected _ hs).eligible.2.1
  have h4 := mul_nonneg (add_nonneg h0 hω) (sub_nonneg.mpr hb)
  linarith only [h1,h2,h3,h4]

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem second_side_claim (i : Fin L.m) (hs : highSecond L i = true)
    (hl : highLower L rx i = false) :
    residualContact L rx i + highCommon L rx i ≤
      (Sites.Bplus:ℝ)-0.073+(Column.d:ℝ)*Column.theta := by
  have hn : ¬ usesLarge L rx i := fun h => Bool.false_ne_true (hl.symm.trans h.2.1)
  rw [high_common_eq,ite_eq_left hs,highAdditional,ite_eq_left hs,hl,ite_eq_right Bool.false_ne_true,
    residualContact]
  split
  · have hj : highJ3 L i ≤ (Column.d:ℝ)*Column.theta-2*(Sites.L:ℝ)*(1-(L.trial i).z) := min_le_right ..
    rw [highZeroExtra,Sites.High.zeroExtra,hs,hl,largeClaim,ite_eq_right hn]
    simp only [Bool.false_eq_true,ite_false,ite_true,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
      show ((2:ℚ):ℝ) = 2 by norm_num,exactRate_cast]
    linarith only [hj,small_price_nn L i]
  rw [highAssignedExtra,Sites.High.assignedExtra,hs,hl]
  simp only [Bool.false_eq_true,ite_false,ite_true,Rat.cast_mul,Rat.cast_add,
    show Sites.γ = gamma from rfl,show Sites.θ = Column.theta from rfl]
  have h0 := Grid.sc_le (by decide +kernel :
    (gamma+Sites.σ)*Column.theta+gamma*y/2+48/100/2 ≤ Column.d*Column.theta)
  push_cast at h0
  have hz : 0.5 ≤ (L.trial i).z := by
    have he : 0.5 < exactRate L rx i := not_le.mp (of_decide_eq_false hl)
    have he' := Grid.sc_le he.le
    rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num] at he'
    exact he'
  have hj : highJ3 L i ≤ 0.48*(1-(L.trial i).z) := min_le_left ..
  linarith only [hj,hz,h0,upperExtra_bound L rx i]

theorem missed_contact_gap {w : Fin L.m → ℝ} (hw : WitnessDirections L w)
    (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m)
    (h2 : (L.step i).increase (L.site i) = 1) (hs : highSecond L i = true)
    (hl : highLower L rx i = false) (hm : MissesSide (L.site i) (L.step i)) :
    contactGap L rx i (w i) ≤ 0 := by
  have hc := (L.localPlan _).branch_strong hx (full _) (L.in_plan i) hs
  have he := (L.localPlan _).missing_funds hx (L.in_plan i) hc hm
  change (Sites.Bplus:ℝ) + (((L.step i).increase (L.site i):ℝ)-1)*(Column.R:ℝ) +
    (Column.d:ℝ)*Column.theta ≤ siteY L L.sideCredit i at he
  have ha := second_side_claim L rx i hs hl
  have hg := mul_nonneg gamma_nn (witness_nn L hw i)
  rw [contactGap,highSurplus,componentFees,h2,Nat.cast_one]
  rw [h2,Nat.cast_one] at he
  linarith only [ha,he,hg,Paths.Global.improvement_nn L i]

end Reservations.Assembly
