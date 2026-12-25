import Reservations.SiteOmitted
import Reservations.SiteLowSettlement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Available payments for the low assigned-member rows (§12)
A secondary site can always pay the sole possible surcharge and the
last column. At a primary site there is no surcharge. The zero-deficit
payment, or the rate margin above z₁, suffices for the last column.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

theorem primary_no_surcharge (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hp : s.increase R = 0) :
    q.sideSurcharge s s.V = 0 := by
  have he : q.assignedLow s s.V ⊆ s.C := by
    intro U hu
    obtain ⟨hv,h,_⟩ := q.low_assigned hx hq hs hz hu
    exact (q.selected _ hs).toAvailable.single hp (q.after _ hs (mem_filter.mp h.1).1)
      hv h.2.2.1.symm
  rw [sideSurcharge,ite_eq_left he]

theorem surcharge_bound (s : Step n) (hz : (s.trial x).z < (Column.k0:ℝ)) :
    q.sideSurcharge s s.V ≤ 0.26 := by
  rw [sideSurcharge]
  split
  · norm_num
  have h := Grid.sc_le (by decide +kernel :
    Column.cQ * Grid.scQ * Column.k0 ≤ 26/100)
  have hn : (0:ℝ) ≤ (Column.cQ:ℝ)*Grid.scQ := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cQ*Grid.scQ)
  push_cast at h
  unfold Grid.incrementCap
  linarith only [h,mul_le_mul_of_nonneg_left hz.le hn]

theorem secondary_low_budget (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hn : s.increase R ≠ 0) :
    q.sideSurcharge s s.V + 0.20 + 0.073*(s.increase R : ℝ) ≤ q.incidencePay hx s := by
  have h1 : (1:ℝ) ≤ s.increase R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr paper_secondary_rates.1)
  have hW := Grid.sc_le (by decide +kernel : 46/100 ≤ Sites.W₀)
  push_cast at hW
  linarith only [hW,h2,q.multi_budget hx hs hn,q.surcharge_bound s hz]

theorem primary_low_zero (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hp : s.increase R = 0) (hd : q.D ≤ 0) : 1 ≤ q.incidencePay hx s := by
  have ha := q.primary_pay hx hs hp
  rw [ite_eq_right hd.not_gt] at ha
  have hb : 1 ≤ paperRates.Bp := by
    have h := Grid.sc_le (by decide +kernel : 1 ≤ Sites.Bp)
    simp only [Sites.Bp,Sites.ωb,Rates.Bp,paperRates] at h ⊢
    push_cast at h ⊢
    rw [mul_assoc 2] at h
    exact h
  have hh := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  have hu := mul_nonneg paper_secondary_rates.2.2.2.2.2.2.1 ((q.selected s hs).site_terms hx).2.1
  linarith only [ha,hb,hh,hu]

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def lowDirect (i : Fin L.m) :=
  (L.step i).increase (L.site i) ≠ 0 ∨ (L.localPlan (L.site i)).D ≤ 0 ∨
  (Sites.z₁:ℝ) ≤ (L.trial i).z

theorem low_margin_bound (i : Fin L.m) :
    35.5*((L.trial i).z-(f:ℝ)) ≤ lowMargin L rx (smallAssigned L i) i := by
  have h : 35.5*(exactRate L rx i - Sites.f) ≤
      Sites.Low.slack (smallAssigned L i) (exactRate L rx i) (exactLarge L rx i) := by
    rw [Sites.Low.slack]
    exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
  have he := Grid.sc_le h
  rw [Rat.cast_mul,Rat.cast_sub,exactRate_cast,show ((35.5:ℚ):ℝ) = 35.5 by norm_num] at he
  exact he

theorem direct_low_credit (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m)
    (hz : (L.trial i).z < (k0:ℝ)) (hd : lowDirect L i) :
    (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V + 0.1155 +
      componentFees L i ≤ siteY L L.sideCredit i + lowMargin L rx (smallAssigned L i) i := by
  let Q := L.localPlan (L.site i)
  have hs := L.in_plan i
  have hm := low_margin_bound L rx i
  have hf := (L.valid i).2.2.2
  have h0 : 0 ≤ lowMargin L rx (smallAssigned L i) i := by linarith only [hm,hf]
  change Q.sideSurcharge (L.step i) (L.step i).V + 0.1155 +
      0.073*((L.step i).increase (L.site i):ℝ) ≤ Q.incidencePay hx (L.step i) + _
  by_cases hp : (L.step i).increase (L.site i) = 0
  · rw [Q.primary_no_surcharge hx (full _) hs hz hp,hp,Nat.cast_zero,mul_zero]
    rcases hd.resolve_left (not_not.mpr hp) with hd|hd
    · linarith only [h0,Q.primary_low_zero hx hs hp hd]
    have hZ : (Sites.z₁:ℝ) = (f:ℝ)+0.0044 := by
      rw [Sites.z₁,Rat.cast_add,show ((0.0044:ℚ):ℝ) = 0.0044 by norm_num]
      rfl
    have he := Q.incidencePay_floor hx hs
    rw [hp,Nat.cast_zero,mul_zero] at he
    split at he <;> linarith only [hd,hZ,hm,he]
  linarith only [h0,Q.secondary_low_budget hx hs hz hp]

end Reservations.Assembly
