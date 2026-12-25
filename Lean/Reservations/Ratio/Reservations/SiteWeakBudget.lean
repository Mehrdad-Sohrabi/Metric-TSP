import Reservations.SiteWeakContact

/-!
# Direct secondary budgets in the first high branch (§12)

The multiplier on the weak deficit is R without the extra direction
and R+γ/2 when the witness contact is selected. Both forms retain the
extra R−δ for each further nonprincipal component.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Laminar Incidence
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

theorem weak_budget (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hw : q.sideCredit s < 1) (hn : s.increase R ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) (hmax : paperRates.R+r ≤ paperRates.d) :
    (Sites.W₀:ℝ) + 2*r*paperRates.θ + ((s.increase R:ℝ)-1)*(paperRates.R-0.073) +
      (paperRates.R+r)*mateDifference x s + 0.073*(s.increase R:ℝ) ≤
    q.incidencePay hx s + r*q.sideCredit s := by
  have he : (Sites.W₀:ℝ) =
      paperRates.R-(2*(paperRates.d-paperRates.R)+paperRates.ω)*paperRates.θ-0.073 := by
    change ((Column.R-(2*(Column.d-Column.R)+Column.rho/Column.v)*Column.theta-0.073:ℚ):ℝ) =
      (Column.R:ℝ)-(2*((Column.d:ℝ)-Column.R)+((Column.rho/Column.v:ℚ):ℝ))*Column.theta-0.073
    push_cast
    rfl
  obtain ⟨hR,_,hω,_⟩ := paper_secondary_rates
  have hb : (s.trial x).b ≤ paperRates.θ := (q.selected _ hs).eligible.2.1
  have hdef := q.weak_deficit hx hs hw
  rw [ite_eq_right hn] at hdef
  have ha := mul_le_mul_of_nonneg_left hdef
    (show 0 ≤ paperRates.R+r by linarith only [hR,hr])
  have hm := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2*(paperRates.d-(paperRates.R+r))+paperRates.ω by linarith only [hmax,hω])
  obtain ⟨h0,h1⟩ := q.bounded hx hs
  have hu := mul_nonneg (sub_nonneg.mpr hmax) (sub_nonneg.mpr h1)
  have hv := mul_nonneg (show 0 ≤ paperRates.d-paperRates.b₀ by
    linarith only [paperRates.gap,paperRates.mg_nn]) h0
  have hk := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  rw [he,incidencePay,Site.Y,account,dite_eq_left hs]
  dsimp only
  simp only [ite_eq_right hn]
  linarith only [ha,hm,hu,hv,hk]

theorem strong_direct (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hw : q.sideCredit s = 1) (hn : s.increase R ≠ 0) :
    0.640 + 0.073*(s.increase R:ℝ) ≤ q.incidencePay hx s := by
  have hb := q.strong_budget hx hs hw
  obtain ⟨hR,hd,hω,_⟩ := paper_secondary_rates
  have ht : (s.trial x).b ≤ paperRates.θ := (q.selected _ hs).eligible.2.1
  have hh := mul_nonneg (show 0 ≤ 2*paperRates.d+paperRates.ω by linarith only [hR,hd,hω])
    (sub_nonneg.mpr ht)
  have hk := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  have ha := mul_nonneg (show 0 ≤ paperRates.d by linarith only [hR,hd])
    (sub_nonneg.mpr (q.bounded hx hs).2)
  have h1 : (1:ℝ) ≤ s.increase R := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hx' := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hR)
  have hc := Grid.sc_le (by decide +kernel : 713/1000 ≤ Sites.Bplus)
  push_cast at hc
  linarith only [hb,hh,hk,ha,hx',hc]

end Reservations.Bands.Region.Schedule
