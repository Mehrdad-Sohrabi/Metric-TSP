import Reservations.SiteLowerJoint

/-!
# Direct payments for the first high branch, at both rate formulas

With vanishing primary deficit, Bp pays either H + J or A + γy/2 + J.
With D' > z and positive primary deficit, dD' pays A + γy/2 and the path
improvement together with ωb pays J. The unassigned case there requires
a separate contact.
-/
namespace Reservations.Sites.High
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200

theorem direct_claim (z : ℚ) (hz : fH ≤ z) (hu : z ≤ 1) :
    let a := decide (z ≤ 0.5)
    zeroExtra a false z + common a false z ≤ Bp ∧
    assignedExtra a false z + γ*y/2 + common a false z ≤ Bp ∧
    assignedExtra a false z + γ*y/2 ≤ d*z := by
  obtain ⟨h0,h1,h2,h3,_⟩ := firstBranch
  have hbp := h3.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hw : 0 ≤ ω := by decide +kernel
  have hg : 0 ≤ γ := by decide +kernel
  have hd : 0 ≤ d := by decide +kernel
  have hj : common (decide (z ≤ 0.5)) false z ≤ ω*(z-fH) := by
    exact mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hw
  have hk : common (decide (z ≤ 0.5)) false z ≤ B/v := by
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hw).trans_eq
      (by decide +kernel : ω*h = B/v)
  have ha : assignedExtra (decide (z ≤ 0.5)) false z + γ*y/2 ≤ (γ/2+0.12)*(1-fH)+γ*y/2 := by
    have ha := mul_le_mul_of_nonneg_left (sub_le_sub_left hz (1:ℚ)) hg
    simp only [assignedExtra,Bool.false_eq_true,ite_false]
    split <;> linarith only [ha,hz,hu]
  refine ⟨?_,?_,(ha.trans (h2.le.trans (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left hz hd)⟩
  · by_cases hl : z ≤ 0.5
    · have he := mul_le_mul_of_nonneg_right (h1.le.trans (min_le_left _ _)) (sub_nonneg.mpr hz)
      have hh := (max_le_iff.mp h0.le).1
      simp only [zeroExtra,Bool.false_eq_true,ite_false,decide_eq_true hl,ite_true]
      rw [decide_eq_true hl] at hj
      linarith only [he,hh,hj,hbp]
    have he := mul_le_mul_of_nonneg_right
      (h1.le.trans ((min_le_right _ _).trans (min_le_left _ _))) (sub_nonneg.mpr (not_le.mp hl).le)
    have hh := (max_le_iff.mp h0.le).2
    have hc : capped (γ*(1-z)/2) ≤ γ*(1-z)/2 := (min_le_right _ _).trans (min_le_left _ _)
    simp only [zeroExtra,Bool.false_eq_true,ite_false,decide_eq_false hl]
    rw [decide_eq_false hl] at hj
    linarith only [he,hh,hj,hbp,hc]
  · have hb := ha.trans (h2.le.trans (min_le_left _ _))
    linarith only [hb,hk,hbp]

end Reservations.Sites.High

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Incidence Bands.Region.Schedule
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem first_direct_claim (i : Fin L.m) (h : highSingle L i) (hs : highSecond L i = false) :
    highZeroExtra L rx i + highCommon L rx i ≤ paperRates.Bp ∧
    highAssignedExtra L rx i + (gamma:ℝ)*y/2 + highCommon L rx i ≤ paperRates.Bp ∧
    highAssignedExtra L rx i + (gamma:ℝ)*y/2 ≤ paperRates.d*(L.trial i).z := by
  have hz : Sites.fH ≤ exactRate L rx i := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast]
    exact h.1
  have hu : exactRate L rx i ≤ 1 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast,Rat.cast_one]
    exact rate_ceiling L i
  have hbp : (Sites.Bp:ℝ) = paperRates.Bp := by
    simp only [Sites.Bp,Sites.ωb,Rates.Bp,paperRates]
    push_cast
    rw [mul_assoc 2]
    rfl
  obtain ⟨h1,h2,h3⟩ := Sites.High.direct_claim (exactRate L rx i) hz hu
  replace h1 := Grid.sc_le h1
  replace h2 := Grid.sc_le h2
  replace h3 := Grid.sc_le h3
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,
    exactRate_cast,hbp] at h1 h2 h3
  simp only [highZeroExtra,highCommon,highAssignedExtra,hs,highLower]
  exact ⟨h1,h2,h3⟩

theorem first_direct_paid (i : Fin L.m) (h : highSingle L i)
    (hs : highSecond L i = false) (hp : (L.step i).increase (L.site i) = 0) :
    ((L.localPlan (L.site i)).D ≤ 0 →
      highZeroExtra L rx i ≤ highSurplus L rx i) ∧
    ((L.localPlan (L.site i)).D ≤ 0 ∨ (L.trial i).z < mateDifference x (L.step i) →
      highAssignedExtra L rx i + (gamma:ℝ)*y/2 ≤ highSurplus L rx i) := by
  let q := L.localPlan (L.site i)
  have hin := L.in_plan i
  have hb := q.primary_pay hx hin hp
  have ht := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hin).1
  have hw : (Sites.ω:ℝ) ≤ 2*paperRates.b₀-paperRates.ω := by
    change (Sites.ω:ℝ) ≤ 2*(Column.share:ℝ)-((Column.rho/Column.v:ℚ):ℝ)
    exact_mod_cast (by decide +kernel : Sites.ω ≤ 2*Column.share-Column.rho/Column.v)
  have hv := mul_le_mul_of_nonneg_right hw ((q.selected (L.step i) hin).site_terms hx).2.1
  have hm := mul_nonneg (show 0 ≤ 2*paperRates.b₀-paperRates.ω from
    paper_secondary_rates.2.2.2.2.2.2.1) ((q.selected (L.step i) hin).site_terms hx).2.1
  have hu : q.incidencePay hx (L.step i) = siteY L L.sideCredit i := rfl
  rw [hu] at hb
  obtain ⟨ha,hc,hd⟩ := first_direct_claim L rx i h hs
  have ho : highOutstanding L rx i = 0 := by simp [highOutstanding,hp]
  have hf : componentFees L i = 0 := by simp [componentFees,hp]
  have hg := Paths.Global.improvement_nn L i
  rw [highSurplus,ho,hf]
  have hz (h₀ : q.D ≤ 0) : paperRates.Bp ≤ siteY L L.sideCredit i := by
    rw [ite_eq_right h₀.not_gt] at hb
    linarith only [ht,hm,hb]
  refine ⟨fun h₀ => by linarith only [hz h₀,ha,hg],?_⟩
  intro h'
  by_cases h₀ : 0 < q.D
  · have hw' := h'.resolve_left h₀.not_ge
    rw [ite_eq_left h₀] at hb
    have hh : highCommon L rx i = highJ L i := by simp [high_common_eq,hs]
    rw [hh]
    have hJ := (high_J_bound L i).1
    have hz' : (L.trial i).z ≤ mateDifference x (L.step i) := hw'.le
    obtain ⟨hR,hd',_⟩ := paper_secondary_rates
    have hpay := mul_le_mul_of_nonneg_left hz' (show 0 ≤ paperRates.d by linarith only [hR,hd'])
    have hdef := q.primary_deficit hx hin hp
    have ha' := (q.bounded hx hin).1
    have hfree := mul_nonneg (show 0 ≤ paperRates.d-paperRates.b₀ by
      linarith only [paperRates.gap,paperRates.mg_nn])
      (show 0 ≤ q.deficit (L.step i)-mateDifference x (L.step i) by linarith only [hdef,ha'])
    change (Sites.ω:ℝ)*(L.trial i).b ≤ _ at hv
    linarith only [hb,hd,hJ,hpay,hfree,hv,ht]
  linarith only [hz (not_lt.mp h₀),hc,hg]

end Reservations.Assembly
