import Reservations.SiteWeakBudget
import Reservations.SiteFirstLimit

/-! # Realizing every first-branch secondary payment at the common budget -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Laminar Incidence
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

def needsWitness (s : Step n) : Prop :=
  q.sideCredit s < 1 ∧ s.increase R = 1 ∧ mateDifference x s ≤ (s.trial x).z

theorem secondary_direct (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hh : (Column.fH:ℝ) ≤ (s.trial x).z) (hn : s.increase R ≠ 0) :
    ∃ p : ℝ, (q.needsWitness s → q.WitnessOffer s p ∧ q.sideCredit s/2 ≤ p) ∧
      (¬ q.needsWitness s → p = 0) ∧
      0.640 + 0.073*(s.increase R:ℝ) ≤ q.incidencePay hx s + (Column.gamma:ℝ)*p := by
  have hg : (0:ℝ) ≤ Column.gamma := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.gamma)
  have hR : 0 ≤ paperRates.R := by linarith only [paper_secondary_rates.1]
  have hb0 := Grid.sc_le (by decide +kernel : 640/1000 ≤ Sites.W₀ + Column.gamma*Column.theta)
  push_cast at hb0
  have hb : 0.640 ≤ (Sites.W₀:ℝ)+(Column.gamma:ℝ)*paperRates.θ := by
    change 0.640 ≤ (Sites.W₀:ℝ)+(Column.gamma:ℝ)*(Column.theta:ℝ)
    linarith only [hb0]
  by_cases hw : q.needsWitness s
  · obtain ⟨p,hp,hle⟩ := q.weak_witness hx hs hw.1 hw.2.1
    refine ⟨p,fun _ => ⟨hp,hle⟩,fun h => (h hw).elim,?_⟩
    have hm : paperRates.R + (Column.gamma:ℝ)/2 ≤ paperRates.d := by
      change (Column.R:ℝ) + (Column.gamma:ℝ)/2 ≤ (Column.d:ℝ)
      exact_mod_cast (by decide +kernel : Column.R + Column.gamma/2 ≤ Column.d)
    have hc := q.weak_budget hx hs hw.1 hn (div_nonneg hg (by norm_num : (0:ℝ) ≤ 2)) hm
    have hu := mul_nonneg (add_nonneg hR (div_nonneg hg (by norm_num : (0:ℝ) ≤ 2))) (q.mateDifference_nn hs)
    have hv := mul_le_mul_of_nonneg_left hle hg
    rw [hw.2.1,Nat.cast_one] at hc ⊢
    linarith only [hc,hb,hu,hv]
  refine ⟨0,fun h => (hw h).elim,fun _ => rfl,?_⟩
  rw [mul_zero,add_zero]
  rcases (q.sideCredit_bounds hx hs).2.eq_or_lt with he|he
  · exact q.strong_direct hx hs he hn
  have hc := q.weak_budget hx hs he hn (le_refl 0)
    (show paperRates.R+0 ≤ paperRates.d by simpa only [add_zero] using paper_secondary_rates.2.1)
  simp only [zero_mul,mul_zero,add_zero] at hc
  by_cases h1 : s.increase R = 1
  · have hd : (s.trial x).z < mateDifference x s := lt_of_not_ge fun h => hw ⟨he,h1,h⟩
    have hu := mul_le_mul_of_nonneg_left (hh.trans hd.le) hR
    have hv : (Column.gamma:ℝ)*paperRates.θ ≤ paperRates.R*(Column.fH:ℝ) := by
      change (Column.gamma:ℝ)*(Column.theta:ℝ) ≤ (Column.R:ℝ)*(Column.fH:ℝ)
      exact_mod_cast (by decide +kernel : Column.gamma*Column.theta ≤ Column.R*Column.fH)
    rw [h1,Nat.cast_one] at hc ⊢
    linarith only [hc,hb,hu,hv]
  have h2 : (2:ℝ) ≤ (s.increase R:ℝ) := by
    exact_mod_cast (show 2 ≤ s.increase R by omega)
  have ht := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr paper_secondary_rates.1)
  have hbase := Grid.sc_le (by decide +kernel : 713/1000 ≤ Sites.W₀ + Column.R)
  push_cast at hbase
  change (713:ℝ)/1000 ≤ (Sites.W₀:ℝ)+paperRates.R at hbase
  linarith only [hc,ht,hbase,mul_nonneg hR (q.mateDifference_nn hs)]

end Reservations.Bands.Region.Schedule
