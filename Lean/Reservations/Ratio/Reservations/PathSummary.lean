import Reservations.RouteLedger
import Reservations.PathShortfall

/-! # From the route bound to the remaining local charges -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

open Grid Paths.Search
def shortTotal (B : L.BasisList) (T : L.ForestList) :=
  ∑ R, R.price*(B R).untestedBill (T R)

def completionTotal (B : L.BasisList) := ∑ R, R.price*(B R).residualCost

theorem profit_bound : 0.12755*Grid.Nsites L ≤ L.profitTotal := by
  rw [profitTotal,site_reindex,mul_sum]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (L.profit_floor R) (d.positive R.level).le

theorem lower_tests (B : L.BasisList) (T : L.ForestList) :
    L.fixedLoss B ≤ L.awardTotal T + L.QO + L.HO + L.shortTotal B T := by
  rw [fixedLoss,awardTotal,QO,HO,sumFinal,shortTotal,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [← mul_add,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left ((B R).lower_tests hx (T R)) (d.positive R.level).le

theorem analytical (hn : 3 ≤ n) (hc : IsMetric c) {K : Labels n}
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (B : L.BasisList) :
    ∃ T, L.Uses B T ∧
      (rate-(Column.rho:ℝ))*L.fixedLoss B ≤ (3/2*lpCost c x-tourOpt c) +
        L.drag K - L.profitTotal + rate*(L.QO+L.HO+L.shortTotal B T) := by
  obtain ⟨T,hT,h⟩ := L.searched_tour hn hc ht full B
  refine ⟨T,hT,?_⟩
  have h₁ := tourOpt_le hc h
  rw [excessCost] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left (L.lower_tests B T) rate_pos.le]

theorem path_funds (hc : IsMetric c) {K : Labels n} (hK : IsKruskal (-c) K)
    (A : TreeFamily L) :
    (A.links hc hK).path ≤ 2*Nsites L + L.missing/2 + L.fixedLoss A.block +
        L.completionTotal A.block := by
  rw [A.link_path,site_reindex,missing,fixedLoss,completionTotal,
    mul_sum,sum_div,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  refine (mul_le_mul_of_nonneg_left ((A.block R).bill_left hx) (d.positive R.level).le).trans_eq ?_
  unfold Region.price specified
  ring

theorem path_analytical (hn : 3 ≤ n) (hc : IsMetric c) {K : Labels n}
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (A : TreeFamily L) :
    ∃ T, L.Uses A.block T ∧
      (rate-(Column.rho:ℝ))*((A.links hc ht).path - (2*Nsites L + L.missing/2 +
        L.completionTotal A.block)) ≤ (3/2*lpCost c x-tourOpt c) +
        L.drag K - L.profitTotal + rate*(L.QO+L.HO+L.shortTotal A.block T) := by
  obtain ⟨T,hT,h⟩ := L.analytical hn hc ht full A.block
  refine ⟨T,hT,le_trans (mul_le_mul_of_nonneg_left ?_ ?_) h⟩
  · linarith only [L.path_funds hc ht A]
  norm_num [rate,Column.rho]

end Schedules

end Reservations.Bands
