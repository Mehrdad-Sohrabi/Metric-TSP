import Reservations.SitePaper

/-!
# Incidence credits for one new nonprincipal component (§12)

Retain the unused part of the deficit after allocation. The weak estimate is
affine in this amount and in the observed witness mass. The two affine
estimates agree at the point where exactly one member misses the component.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

private theorem one_payment (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) :
    2.6 * high R s + paperRates.R * (1 + q.sideCredit s) -
      (2 * paperRates.d + paperRates.ω) * (s.trial x).b +
      paperRates.d * (q.deficit s - q.allocated s) + 0.524 * q.allocated s ≤
        q.incidencePay hx s := by
  have hl : 0.524 ≤ paperRates.d-paperRates.b₀ := by
    have h := Grid.sc_le (by decide +kernel : 524/1000 ≤ Column.d-Column.share)
    push_cast at h
    change _ ≤ (Column.d:ℝ)-Column.share
    linarith only [h]
  have hh := mul_le_mul_of_nonneg_right hl (q.bounded hx hs).1
  rw [incidencePay,Site.Y,account,dite_eq_left hs]
  dsimp only
  simp only [h1,Nat.cast_one,one_ne_zero,ite_false]
  rw [show paperRates.b₁ = 2.6 from rfl]
  linarith only [hh]

theorem strong_one_payment (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hw : q.sideCredit s = 1) :
    0.849 + 2.6 * high R s + 0.524 * q.allocated s ≤ q.incidencePay hx s := by
  have hb : (s.trial x).b ≤ paperRates.θ := (q.selected s hs).eligible.2.1
  obtain ⟨hr,hd,ho,_⟩ := paper_secondary_rates
  have hh := q.one_payment hx hs h1
  rw [hw] at hh
  have ha : 0.849 ≤ 2*paperRates.R - (2*paperRates.d + paperRates.ω)*paperRates.θ := by
    have h := Grid.sc_le (by decide +kernel : 849/1000 ≤
      2*Column.R - (2*Column.d + Column.rho/Column.v)*Column.theta)
    simp only [paperRates]
    push_cast at h ⊢
    linarith only [h]
  have hp := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2*paperRates.d + paperRates.ω by linarith only [hr,hd,ho])
  have hd' := mul_nonneg (show 0 ≤ paperRates.d by linarith only [hr,hd])
    (sub_nonneg.mpr (q.bounded hx hs).2)
  linarith only [hh,hp,ha,hd']

/-- Interpolate the basic weak deficit with a lower bound on the
unallocated mass. The latter can be zero or the outside mass of one end. -/
theorem weak_one_payment (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hw : q.sideCredit s < 1) {a : ℝ}
    (ha : 0 ≤ a) (hD : a ≤ q.deficit s - q.allocated s) :
    0.538 + 2.6 * high R s + 1.16 * mateDifference x s + 0.524 * q.allocated s +
      0.723 * a + 1.69 * (paperRates.θ - (s.trial x).b) ≤
        q.incidencePay hx s := by
  have hb : (s.trial x).b ≤ paperRates.θ := (q.selected s hs).eligible.2.1
  have hn : s.increase R ≠ 0 := by omega
  have hc := q.weak_deficit hx hs hw
  rw [ite_eq_right hn] at hc
  have hl : 1.16 ≤ paperRates.R := by
    have h := Grid.sc_le (by decide +kernel : 116/100 ≤ Column.R)
    push_cast at h
    change _ ≤ (Column.R:ℝ)
    linarith only [h]
  have he : 0.723 ≤ paperRates.d-paperRates.R := by
    have h := Grid.sc_le (by decide +kernel : 723/1000 ≤ Column.d-Column.R)
    push_cast at h
    change _ ≤ (Column.d:ℝ)-Column.R
    linarith only [h]
  have hf : 1.69 ≤ 2*(paperRates.d-paperRates.R)+paperRates.ω := by
    have h := Grid.sc_le (by decide +kernel : 169/100 ≤
      2*(Column.d-Column.R)+Column.rho/Column.v)
    simp only [paperRates]
    push_cast at h ⊢
    linarith only [h]
  have h0 : 0.538 ≤ paperRates.R-(2*(paperRates.d-paperRates.R)+paperRates.ω)*paperRates.θ := by
    have h := Grid.sc_le (by decide +kernel : 538/1000 ≤ Column.R-
      (2*(Column.d-Column.R)+Column.rho/Column.v)*Column.theta)
    simp only [paperRates]
    push_cast at h ⊢
    linarith only [h]
  have h1' := mul_le_mul_of_nonneg_left hc (show 0 ≤ paperRates.R by linarith only [hl])
  have h2 := mul_le_mul he hD ha (show 0 ≤ paperRates.d-paperRates.R by linarith only [he])
  have h3 := mul_le_mul_of_nonneg_right hl (q.mateDifference_nn hs)
  have h4 := mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hb)
  linarith only [q.one_payment hx hs h1,h1',h2,h3,h4,h0]

/-- A witness of small mass has a higher guaranteed payment. -/
theorem weak_credit_payment (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hw : q.sideCredit s < 1) :
    1.067 + 2.6 * high R s + 1.16 * mateDifference x s + 0.524 * q.allocated s ≤
      q.incidencePay hx s + 0.724 * q.sideCredit s := by
  have hb : (s.trial x).b ≤ paperRates.θ := (q.selected s hs).eligible.2.1
  have hn : s.increase R ≠ 0 := by omega
  have hc := q.weak_deficit hx hs hw
  rw [ite_eq_right hn] at hc
  have hl : 1.16 ≤ paperRates.d := by
    have h := Grid.sc_le (by decide +kernel : 116/100 ≤ Column.d)
    push_cast at h
    change _ ≤ (Column.d:ℝ)
    linarith only [h]
  have he : paperRates.d-paperRates.R ≤ 0.724 := by
    have h := Grid.sc_le (by decide +kernel : Column.d-Column.R ≤ 724/1000)
    push_cast at h
    change (Column.d:ℝ)-Column.R ≤ _
    linarith only [h]
  have h0 : 1.067 ≤ paperRates.R-paperRates.ω*paperRates.θ := by
    have h := Grid.sc_le (by decide +kernel : 1067/1000 ≤ Column.R-
      Column.rho/Column.v*Column.theta)
    simp only [paperRates]
    push_cast at h ⊢
    linarith only [h]
  have h1' := mul_le_mul_of_nonneg_left hc (show 0 ≤ paperRates.d by linarith only [hl])
  have h2 := mul_le_mul_of_nonneg_right he (q.sideCredit_bounds hx hs).1
  have h3 := mul_le_mul_of_nonneg_right hl (q.mateDifference_nn hs)
  have h4 := mul_le_mul_of_nonneg_left hb paper_secondary_rates.2.2.1
  linarith only [q.one_payment hx hs h1,h1',h2,h3,h4,h0]

theorem weak_b_payment (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hw : q.sideCredit s < 1)
    (hm : (s.trial x).b ≤ q.deficit s - q.allocated s) :
    0.8025 + 2.6 * high R s + 1.16 * mateDifference x s + 0.524 * q.allocated s ≤
      q.incidencePay hx s := by
  have hb : (s.trial x).b ≤ paperRates.θ := (q.selected s hs).eligible.2.1
  have ht : 0.36585 ≤ paperRates.θ := by change 0.36585 ≤ (Column.theta:ℝ); norm_num [Column.theta]
  have he := q.weak_one_payment hx hs h1 hw ((q.selected s hs).site_terms hx).2.1 hm
  linarith only [he,hb,ht]

theorem strong_b_payment (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hw : q.sideCredit s = 1)
    (hm : (s.trial x).b ≤ q.deficit s - q.allocated s) :
    1.53 + 2.6 * high R s + 0.524 * q.allocated s ≤ q.incidencePay hx s := by
  have hb : (s.trial x).b ≤ paperRates.θ := (q.selected s hs).eligible.2.1
  obtain ⟨hr,hd,ho,_⟩ := paper_secondary_rates
  have hh := q.one_payment hx hs h1
  rw [hw] at hh
  have ha : 1.53 ≤ 2*paperRates.R - (paperRates.d + paperRates.ω)*paperRates.θ := by
    have h := Grid.sc_le (by decide +kernel : 153/100 ≤
      2*Column.R - (Column.d + Column.rho/Column.v)*Column.theta)
    simp only [paperRates]
    push_cast at h ⊢
    linarith only [h]
  have hp := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ paperRates.d + paperRates.ω by linarith only [hr,hd,ho])
  have hd' := mul_le_mul_of_nonneg_left hm (show 0 ≤ paperRates.d by linarith only [hr,hd])
  linarith only [hh,hp,ha,hd']

end Reservations.Bands.Region.Schedule
