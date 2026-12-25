import Reservations.CloudAcyclicMarginV
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Incidence funds used by a silent secondary mate. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Incidence
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

theorem silent_strong (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hh : q.sideCredit s = 1) :
    (Sites.Bplus:ℝ) + ((s.increase R:ℝ)-1)*paperRates.R +
      1.39*(q.deficit s - q.allocated s) + 0.49*q.deficit s +
      3*(paperRates.θ - (s.trial x).b) ≤ q.incidencePay hx s := by
  have hp : s.increase R ≠ 0 := fun he =>
    zero_ne_one ((q.sideCredit_primary hx hs he).symm.trans hh)
  have hb : (Sites.Bplus:ℝ) = 2*paperRates.R-(2*paperRates.d+paperRates.ω)*paperRates.θ := by
    change ((2*Column.R-(2*Column.d+Column.rho/Column.v)*Column.theta:ℚ):ℝ) =
      2*(Column.R:ℝ)-(2*(Column.d:ℝ)+((Column.rho/Column.v:ℚ):ℝ))*Column.theta
    push_cast
    rfl
  have hd : 1.88 ≤ paperRates.d := by
    change 1.88 ≤ (Column.d:ℝ)
    linarith only [Assembly.Mate.rates.2.2.1]
  have hu : paperRates.b₀ ≤ 1.39 := by
    change (Column.share:ℝ) ≤ 1.39
    norm_num [Column.share]
  have hw : 3 ≤ 2*paperRates.d + paperRates.ω := by
    linarith only [hd,paper_secondary_rates.2.2.1]
  have hn := q.bounded hx hs
  have ht : (s.trial x).b ≤ paperRates.θ := (q.selected _ hs).eligible.2.1
  have a := mul_nonneg (sub_nonneg.mpr hd) (hn.1.trans hn.2)
  have b := mul_nonneg (sub_nonneg.mpr hu) hn.1
  have t := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ht)
  have h := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  rw [incidencePay,Site.Y,account,dite_eq_left hs,hb]
  dsimp only
  simp only [ite_eq_right hp,hh]
  linarith only [a,b,t,h]

theorem silent_weak (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hp : s.increase R ≠ 0) (hw : q.sideCredit s < 1) :
    paperRates.R*((s.increase R:ℝ)-1) + 0.073 + 0.465 + 1.16*mateDifference x s ≤
      q.incidencePay hx s := by
  obtain ⟨hR,hd,hω,hf,_⟩ := paper_secondary_rates
  obtain ⟨ha,hD⟩ := q.bounded hx hs
  have hb : (s.trial x).b ≤ paperRates.θ := (q.selected _ hs).eligible.2.1
  have ha' := mul_nonneg (show 0 ≤ paperRates.d-paperRates.b₀ by
    linarith only [paperRates.gap,paperRates.mg_nn]) ha
  have hR0 : 0 ≤ paperRates.R := by linarith only [hR]
  have m := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  have hr : 1.16 ≤ paperRates.R := Assembly.Mate.rates.2.2.2.1
  have hh := q.weak_deficit hx hs hw
  rw [ite_eq_right hp] at hh
  have a := mul_le_mul_of_nonneg_left hh hR0
  have b := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hD)
  have e := mul_le_mul_of_nonneg_left hb hf
  have r := mul_le_mul_of_nonneg_right hr (q.mateDifference_nn hs)
  have z : 0.465 ≤ paperRates.R - (2*(paperRates.d-paperRates.R)+paperRates.ω)*paperRates.θ - 0.073 := by
    have hz := sc_le (by decide +kernel : 465/1000 ≤ Column.R -
      (2*(Column.d-Column.R)+Column.rho/Column.v)*Column.theta-73/1000)
    simp only [paperRates]
    push_cast at hz ⊢
    linarith only [hz]
  rw [incidencePay,Site.Y,account,dite_eq_left hs]
  dsimp only
  simp only [ite_eq_right hp]
  linarith only [a,b,e,ha',r,z,m]

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Bands.Schedules Laminar Column
open Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {C : ChildTrees D} {i : Fin L.m} {g : ℝ}

theorem strong_funds (sec : (L.step i).increase (L.site i) ≠ 0)
    (hs : (L.localPlan (L.site i)).sideCredit (L.step i) = 1)
    (hm : (L.step i).increase (L.site i) = 1 → MissesSide (L.site i) (L.step i))
    (he : eligible L C i g) :
    (Sites.Bplus:ℝ)-0.073 + 0.321 + 0.49*(L.trial i).z + (gamma:ℝ)*g + penalty L i ≤ funds L i := by
  let q := L.localPlan (L.site i)
  have hh : (Sites.Bplus:ℝ) + (((L.step i).increase (L.site i):ℝ)-1)*(Column.R:ℝ) +
      1.39*(q.deficit (L.step i) - q.allocated (L.step i)) + 0.49*q.deficit (L.step i) +
      3*((theta:ℝ) - (L.trial i).b) ≤ siteY L L.sideCredit i :=
    q.silent_strong hx (L.in_plan i) hs
  have hγ := mul_le_mul_of_nonneg_right rates.2.1 he.1
  have hz : (L.trial i).z = 1-(L.trial i).x-(L.trial i).b := rfl
  have hb : (L.trial i).b ≤ (theta:ℝ) := (L.selected i).eligible.2.1
  have hi := Paths.Global.improvement_nn L i
  rw [funds,componentFees,penalty]
  by_cases h : (L.step i).increase (L.site i) = 1
  · have hv := removedVolume_one L C i sec (hm h) he.2.2.2 he.2.2.1
    have hm' : (L.trial i).b ≤ q.deficit (L.step i) - q.allocated (L.step i) :=
      q.missing_deficit hx (L.in_plan i) sec (hm h)
    rw [h,Nat.cast_one] at hh ⊢
    rw [ite_eq_right (by decide : ¬ 2 ≤ (1:ℕ))]
    dsimp only [q] at hh hm'
    linarith only [hh,hγ,hz,hb,hi,hv,hm',rates.2.2.2.2.1]
  have h2 : 2 ≤ (L.step i).increase (L.site i) := by omega
  have hv := he.2.2.2.trans (removedVolume_le L C i sec)
  have hm' := (q.bounded hx (L.in_plan i)).2
  rw [ite_eq_left h2]
  dsimp only [q] at hh hm'
  linarith only [hh,hγ,hz,hb,hi,hv,hm',rates.2.2.2.1,(L.valid i).2.1]

theorem weak_funds (sec : (L.step i).increase (L.site i) ≠ 0)
    (hs : (L.localPlan (L.site i)).sideCredit (L.step i) < 1)
    (he : eligible L C i g) :
    0.465 + 1.16*(L.trial i).z + (gamma:ℝ)*g + penalty L i ≤ funds L i := by
  let q := L.localPlan (L.site i)
  have hh : (Column.R:ℝ)*(((L.step i).increase (L.site i):ℝ)-1) + 0.073 + 0.465 +
      1.16*mateDifference x (L.step i) ≤ siteY L L.sideCredit i :=
    q.silent_weak hx (L.in_plan i) sec hs
  have hγ := mul_le_mul_of_nonneg_right rates.2.1 he.1
  have hi := Paths.Global.improvement_nn L i
  rw [funds,componentFees,penalty]
  split
  · linarith only [hh,hi,hγ,he.1,he.2.2.1,rates.2.2.2.1]
  next hn =>
    have h : (L.step i).increase (L.site i) = 1 := by omega
    rw [h,Nat.cast_one] at hh ⊢
    linarith only [hh,hi,hγ,he.1,he.2.2.1]

end Reservations.Assembly.Mate
