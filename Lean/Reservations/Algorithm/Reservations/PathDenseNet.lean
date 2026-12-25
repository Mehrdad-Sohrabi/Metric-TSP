import Reservations.PathDenseRates

/-!
# Combining the actual trials and the high-rate pressure comparison
A sparse and a dense estimate are both available on every complex block.
They have opposite slopes in the cycle rank.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

/-- Number of marks left after direct-edge completion. -/
def residualMarks (B : q.BlockTrees) (J : Finset (Piece n)) : ℝ :=
  min ((q.marked J).card:ℝ) ((q.spare (B.heavy J) J:ℝ) +
    ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 + q.endPenalty J)

theorem heavy_rate_pressure (B : q.BlockTrees) (hj : q.relevant J) :
    0.489*(q.cycles J:ℝ) - 0.128*(q.spare (B.heavy J) J:ℝ) -
      0.158*((q.heavyClasses (B.heavy J) J).card:ℝ) ≤
      wi*(q.circuit J).pressure - (wi - Paths.Price.w₀)*q.endFee J := by
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis J hb
  have he := B.best J hb
  have h₁ : (((B.tree J \ B.heavy J).card:ℝ) + (q.strings J).card) + 1 =
      (q.terminals J).card + (q.cycles J:ℝ) := by
    exact_mod_cast q.rank_excess hj hh he.toForest he.keeps
  have h₂ : (((B.tree J \ B.heavy J).card:ℝ) + 1) =
      (q.heavyClasses (B.heavy J) J).card + ((q.isolates J).card:ℝ) := by
    exact_mod_cast q.completion_count hj.1 hh he.toForest he.keeps
  have h₃ : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast q.spare_nn hj.1 hh (q.relevant_two hj)
  obtain ⟨hw,_,_,_,hz,hs,hr⟩ := dense_rates
  have hp := mul_le_mul_of_nonneg_left ((q.circuit J).pressure_strings hj) hw
  have h₄ := end_count hj.1
  rw [endFee]
  unfold spare at *
  push_cast at *
  linarith only [h₁,h₂,h₃,h₄,hp,
    Nat.cast_nonneg (α:=ℝ) (q.heavyClasses (B.heavy J) J).card,
    mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (q.strings J).card),
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (q.activeEnds J).card)]

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem high_credit (hx : x ∈ subtourLP n) (hq : q.Full) (hsat : A.Saturated)
    (hj : q.relevant J) :
    0.489*(q.cycles J:ℝ) - 0.128*(q.spare (B.heavy J) J:ℝ) -
      0.158*((q.heavyClasses (B.heavy J) J).card:ℝ) ≤
      q.pressureCredit J + qE*q.hardLoss J + (q.hardLoss J - P.secondUse A J) +
        0.167*(P.dense J:ℝ) := by
  have h₀ := (A.blocks J hj.1).dirs.reserve_bill (q.circuit J) hx hj (hsat J hj.1)
  have h₁ := mul_le_mul_of_nonneg_left (exposure_exact hx hq hj.1) dense_rates.1
  have h₂ := q.weight_le_credit J dense_rates.1 le_rfl
  rw [max_eq_left (sub_nonneg.mpr weight_limits.2.1)] at h₂
  rw [secondUse,dite_eq_left hj.1,dense]
  linarith only [h₀,h₁,h₂,heavy_rate_pressure B hj]

theorem dense_ledger (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.blockNet A G J + B.refund J + qE*q.hardLoss J + (q.hardLoss J - P.secondUse A J) +
      q.directBudget J + 0.0419*P.groupsAt A J + 0.063*directCount B J ≤
      0.209*(P.dense J:ℝ) + 0.365*residualMarks B J -
      0.160*((q.isolates J).card:ℝ) - 1.160*(q.spare (B.heavy J) J:ℝ) -
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  have hh := P.net_failures A G hx hq hs hsat hj
  have he := P.net_marked_fails A G hx hq hs hsat hj
  have ha := captured_direct (B:=B) hx hq hj
  have hf : (P.failures J:ℝ) ≤ P.dense J := Nat.cast_le.mpr (P.fails_le_dense J)
  have hd : 0 ≤ directCount B J := le_max_left _ _
  unfold residualMarks
  rcases le_total ((q.marked J).card:ℝ)
      ((q.spare (B.heavy J) J:ℝ) + ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 +
        q.endPenalty J) with h|h
  · rw [min_eq_left h]
    linarith only [hh,ha,hf,hd]
  rw [min_eq_right h]
  linarith only [he,hf]

theorem dense_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.blockNet A G J + B.refund J + q.directBudget J + 0.0419*P.groupsAt A J +
      0.063*directCount B J ≤
      0.209*(q.cycles J:ℝ) + 0.365*residualMarks B J +
      0.258*((q.isolates J).card:ℝ) - 0.742*(q.spare (B.heavy J) J:ℝ) +
      0.050*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) + 0.418 := by
  have hd := P.dense_bound hx hq hj A
  rw [q.rank_decomposition (B.heavy J) hj] at hd
  linarith only [hd,P.dense_ledger A G hx hq hs hsat hj,P.second_le A hx hj,
    mul_nonneg qe_nonneg (q.hard_nn hx J)]

theorem dense_funded (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.blockNet A G J + B.refund J + q.directBudget J + 0.0419*P.groupsAt A J +
      0.063*directCount B J ≤ q.pressureCredit J -
      0.113*(q.cycles J:ℝ) + 0.365*residualMarks B J +
      0.592*((q.isolates J).card:ℝ) - 0.280*(q.spare (B.heavy J) J:ℝ) +
      1.210*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) + 0.910 := by
  have hd := P.dense_bound hx hq hj A
  rw [q.rank_decomposition (B.heavy J) hj] at hd
  linarith only [hd,P.dense_ledger A G hx hq hs hsat hj,P.high_credit A hx hq hsat hj]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.dense_funded
