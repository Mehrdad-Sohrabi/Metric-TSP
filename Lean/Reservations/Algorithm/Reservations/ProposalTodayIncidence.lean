import Reservations.ProposalTodayBudget
import Reservations.SiteConnectorCost
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Funding omitted witness mass at secondary low sites

The two ends are disjoint. Their actual exterior masses are part of
the deficit that was never allocated to a later site. Keeping the
unused (d−R) part of the weak estimate pays both omitted charges.
The strong estimate already leaves the entire d part unused.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence
set_option maxHeartbeats 2750000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

def omittedCharge (R : Region d) (s : Step n) :=
  1.26*(Column.gamma:ℝ)*(min 0.36 (R.outer s.U) + min 0.36 (R.outer s.V))

theorem exterior_unused (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hn : s.increase R ≠ 0) :
    R.outer s.U + R.outer s.V ≤ q.deficit s - q.allocated s := by
  have h₁ := q.room hx hs (show s.U ∈ s.ends from mem_insert_self _ _)
  have h₂ := q.room hx hs (show s.V ∈ s.ends from mem_insert_of_mem (mem_singleton_self _))
  have h₃ := q.allocation_with_final hx hs
  rw [future] at h₃
  simp only [load,sum_add_distrib] at h₃
  rw [deficit,ite_eq_right hn]
  linarith only [h₁,h₂,h₃,q.prior_nn hx s s.U,q.prior_nn hx s s.V,
    ((q.selected s hs).site_terms hx).2.2]

theorem omitted_le_exterior (R : Region d) (s : Step n) :
    omittedCharge R s ≤ 1.26*(Column.gamma:ℝ)*(R.outer s.U + R.outer s.V) :=
  mul_le_mul_of_nonneg_left (add_le_add (min_le_right _ _) (min_le_right _ _))
    (mul_nonneg (by norm_num) HeadPole.gamma_nn)

theorem omitted_cap (R : Region d) (s : Step n) :
    omittedCharge R s ≤ 0.45 := by
  have hh : 1.26*(Column.gamma:ℝ)*(0.36+0.36) ≤ 0.45 := by
    have h := Grid.sc_le (by decide +kernel :
      126/100*Column.gamma*(36/100+36/100) ≤ 45/100)
    push_cast at h
    linarith only [h]
  exact (mul_le_mul_of_nonneg_left (add_le_add (min_le_left _ _) (min_le_left _ _))
    (mul_nonneg (by norm_num) HeadPole.gamma_nn)).trans hh

theorem omitted_unused (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hn : s.increase R ≠ 0) :
    omittedCharge R s ≤ (paperRates.d-paperRates.R)*(q.deficit s - q.allocated s) := by
  have h : 1.26*(Column.gamma:ℝ) ≤ paperRates.d-paperRates.R := by
    change _ ≤ (Column.d:ℝ)-Column.R
    have h := Grid.sc_le (by decide +kernel : 126/100*Column.gamma ≤ Column.d-Column.R)
    push_cast at h
    linarith only [h]
  exact (omitted_le_exterior _ _).trans (mul_le_mul h (q.exterior_unused hx hs hn)
    (add_nonneg (R.outer_nn hx _) (R.outer_nn hx _)) (sub_nonneg.mpr paper_secondary_rates.2.1))

theorem weak_unused (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hw : q.sideCredit s < 1) (hn : s.increase R ≠ 0) :
    (Sites.W₀:ℝ) + ((s.increase R:ℝ)-1)*(paperRates.R-0.073) +
      paperRates.R*mateDifference x s + 0.073*(s.increase R:ℝ) +
      (paperRates.d-paperRates.R)*(q.deficit s-q.allocated s) ≤
    q.incidencePay hx s := by
  have he : (Sites.W₀:ℝ) =
      paperRates.R-(2*(paperRates.d-paperRates.R)+paperRates.ω)*paperRates.θ-0.073 := by
    change ((Column.R-(2*(Column.d-Column.R)+Column.rho/Column.v)*Column.theta-0.073:ℚ):ℝ) =
      (Column.R:ℝ)-(2*((Column.d:ℝ)-Column.R)+((Column.rho/Column.v:ℚ):ℝ))*Column.theta-0.073
    push_cast
    rfl
  obtain ⟨hR,hd,hω,hf,_⟩ := paper_secondary_rates
  have hb : (s.trial x).b ≤ paperRates.θ := (q.selected _ hs).eligible.2.1
  have hdef := q.weak_deficit hx hs hw
  rw [ite_eq_right hn] at hdef
  have ha := mul_le_mul_of_nonneg_left hdef (show 0 ≤ paperRates.R by linarith only [hR])
  have hm := mul_le_mul_of_nonneg_left hb hf
  have hv := mul_nonneg (show 0 ≤ paperRates.d-paperRates.b₀ by
    linarith only [paperRates.gap,paperRates.mg_nn]) (q.bounded hx hs).1
  have hk := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  rw [he,incidencePay,Site.Y,account,dite_eq_left hs]
  dsimp only
  simp only [ite_eq_right hn]
  linarith only [ha,hm,hv,hk]

theorem secondary_omitted (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hn : s.increase R ≠ 0) :
    (Sites.W₀:ℝ) + ((s.increase R:ℝ)-1)*(paperRates.R-0.073) +
      0.073*(s.increase R:ℝ) + omittedCharge R s ≤ q.incidencePay hx s := by
  obtain ⟨hR,hd,hω,_⟩ := paper_secondary_rates
  have fee := q.omitted_unused hx hs hn
  have hR₀ : 0 ≤ paperRates.R := by linarith only [hR]
  rcases (q.sideCredit_bounds hx hs).2.eq_or_lt with hh|hh
  · have hb := q.strong_budget hx hs hh
    have ht : (s.trial x).b ≤ paperRates.θ := (q.selected _ hs).eligible.2.1
    have hθ := mul_nonneg (show 0 ≤ 2*paperRates.d+paperRates.ω by linarith only [hR,hd,hω])
      (sub_nonneg.mpr ht)
    have hk := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
    have ha := mul_nonneg hR₀ (sub_nonneg.mpr (q.bounded hx hs).2)
    have hw := Grid.sc_le (by decide +kernel : Sites.W₀ + 73/1000 ≤ Sites.Bplus)
    push_cast at hw
    linarith only [hb,hθ,hk,ha,hw,fee]
  linarith only [q.weak_unused hx hs hh hn,fee,mul_nonneg hR₀ (q.mateDifference_nn hs)]

theorem secondary_low_omitted (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hn : s.increase R ≠ 0) :
    q.sideSurcharge s s.V + 0.20 + 0.073*(s.increase R : ℝ) + omittedCharge R s ≤
      q.incidencePay hx s := by
  have h1 : (1:ℝ) ≤ s.increase R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr paper_secondary_rates.1)
  have hW := Grid.sc_le (by decide +kernel : 46/100 ≤ Sites.W₀)
  push_cast at hW
  linarith only [hW,h2,q.secondary_omitted hx hs hn,q.surcharge_bound s hz]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.secondary_low_omitted
