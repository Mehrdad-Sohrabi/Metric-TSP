import Reservations.ProposalTodayCapped

/-! # Consequences for the head proposal obstructions from §8

The first proposition is definitionally the surviving-cell obstruction
from ProposalReduction. The second is the first half of ChartFailure.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Column
set_option maxHeartbeats 4000000

def rowFailure (e : ℝ) : Prop :=
  ∃ r q : ℚ, (r,q) ∈ headData ∧ e ≤ (r:ℝ) ∧ ∃ u T : ℝ,
    0 ≤ e ∧ e < u ∧ u ≤ 1/2 ∧ 0 ≤ T ∧ T < u-e ∧
    (q:ℝ) * min (factorI e u T) (factorY e u T) < 1

theorem no_row (e : ℝ) : ¬ rowFailure e := by
  rintro ⟨r,q,hr,hu,u,T,hn,h₁,h₂,h₃,h₄,h₅⟩
  exact h₅.not_ge (row_prices hr hn hu h₁ h₂ h₃ h₄)

def obstruction (e u T b : ℝ) :=
  0 ≤ e ∧ e ≤ 0.24 ∧ e < u ∧ u ≤ 1/2 ∧ 0 ≤ T ∧ T < u-e ∧
  (K:ℝ) * min (factorI e u T) (factorY e u T) < b

theorem ordinary_clear {j : ℚ} {u T b : ℝ}
    (h : obstruction j u T b) : (Sites.Low.coeff j:ℝ) < b := by
  obtain ⟨hn,he,hu,hi,ht,hl,hb⟩ := h
  have hj : 0 ≤ j := Rat.cast_nonneg.mp hn
  rcases lt_or_ge j 0.24 with h1|h1
  · exact (ordinary_price hj h1 hu hi ht hl).trans_lt hb
  have hz : Sites.Low.coeff j = 0 := by
    have hu' : Sites.headRows.find? (fun r => decide (j < r.hi)) = none := by
      apply List.find?_eq_none.mpr
      intro z hz
      have g := List.all_eq_true.mp prices_checked z hz
      simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at g
      simp [((g.1.1.2).trans h1).not_gt]
    simp [Sites.Low.coeff,Sites.Low.lookup,hu']
  have p : (⟨0.238,0.240,11.533190,0.67109⟩ : Sites.HeadRow) ∈ Sites.headRows := by
    exact List.getElem_mem (by decide +kernel : 150 < Sites.headRows.length)
  have last := full_prices p hn (he.trans_eq (by norm_num)) hu hi ht hl
  have hz' : 0 < min (factorI j u T) (factorY j u T) := by
    apply pos_of_mul_pos_right (zero_lt_one.trans_le last)
    norm_num
  rw [hz,Rat.cast_zero]
  exact (mul_pos (by norm_num [K]) hz').trans hb

theorem capped_large {j : ℚ} {u T : ℝ} (he : j < 0.14)
    (h : obstruction j u T (capped j)) : 0.28 < u ∧
      0.5-3*j ≤ Sites.Low.coeff j * (0.56-2*j) := by
  obtain ⟨hn,_,hu,_,ht,hl,hb⟩ := h
  have hj : 0 ≤ j := Rat.cast_nonneg.mp hn
  exact ⟨lt_of_not_ge fun hi => hb.not_ge (cap_bonus hj he hu hi ht hl),
    ordinary_large hj (by linarith)⟩

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.no_row
#print axioms Reservations.Exterior.Proposals.Small.Survivor.ordinary_clear
#print axioms Reservations.Exterior.Proposals.Small.Survivor.capped_large
