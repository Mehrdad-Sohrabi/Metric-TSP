import Reservations.CertPoissonSeries

noncomputable section
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 350000
set_option maxRecDepth 3000

def poiPoint (s j : ℕ) := Real.exp (-((s:ℝ)/100)) * (((s:ℝ)/100)^j / (j.factorial:ℝ))

theorem scaled_poi (s j a : ℕ) :
    ((100000000*s^j*a:ℕ):ℝ) / ((100^j * fct j * tden:ℕ):ℝ) =
    100000000 * ((a:ℝ)/tden * (((s:ℝ)/100)^j / (j.factorial:ℝ))) := by
  have hp := tden_pos
  rw [fct_eq]
  push_cast
  rw [div_pow]
  field_simp

theorem scaled_poi_bounds (s j : ℕ) :
    (poiLo (poissonLower s) s j:ℝ) ≤ 100000000 * poiPoint s j ∧
      100000000 * poiPoint s j ≤ (poiHi (poissonUpper s) s j:ℝ) := by
  have hD : 0 < 100^j * fct j * tden := by
    rw [fct_eq]
    have : 0 < tden := by decide
    positivity
  have hL := (nat_round hD (100000000*s^j*poissonLower s)).1
  have hU := (nat_round hD (100000000*s^j*poissonUpper s)).2
  rw [scaled_poi] at hL hU
  have hn : 0 ≤ ((s:ℝ)/100)^j / (j.factorial:ℝ) := by positivity
  have he := poisson_bounds s
  have hL' := hL.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he.1 hn)
    (by norm_num : (0:ℝ) ≤ 100000000))
  have hU' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he.2 hn)
    (by norm_num : (0:ℝ) ≤ 100000000)).trans hU
  exact ⟨hL',hU'⟩

def P5.tabulate (L U : ℕ → ℕ) : P5 :=
  ⟨U 0, U 1, U 2, U 3, U 4, L 0, L 1, L 2, L 3, L 4⟩

theorem P5.tabulate_bounds {L U : ℕ → ℕ} {f : ℕ → ℝ}
    (h : ∀ j, (L j:ℝ) ≤ 100000000 * f j ∧ 100000000 * f j ≤ (U j:ℝ)) :
    (P5.tabulate L U).Bounds f := by
  intro j hj
  interval_cases j
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4

theorem probsP_eq (s : ℕ) :
    probsP s = P5.tabulate (poiLo (poissonLower s) s) (poiHi (poissonUpper s) s) := by
  have hu : Nat.sub (tayE s) (tayO s) = poissonUpper s := rfl
  have hl : Nat.sub (poissonUpper s) (Nat.pow s 24) = poissonLower s := rfl
  unfold probsP
  dsimp only
  rw [hu,hl]
  rfl

theorem probsP_bounds (s : ℕ) : (probsP s).Bounds (poiPoint s) := by
  rw [probsP_eq]
  exact P5.tabulate_bounds (scaled_poi_bounds s)

end Reservations.Exterior.CertKernel
