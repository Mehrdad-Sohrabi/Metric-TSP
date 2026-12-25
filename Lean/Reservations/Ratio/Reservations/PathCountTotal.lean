import Reservations.PathCountLedger
import Reservations.PathSummary

/-! # A route comparison depending only on local ranks, incidences and prices -/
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
def FirstPlan (B : L.BasisList) := ∀ R, (B R).Priority

def preferred : TreeFamily L :=
  TreeFamily.ofBlocks (fun R => (L.localPlan R).first_trees.choose)

theorem firstPlan_preferred : L.FirstPlan L.preferred.block :=
  fun R => (L.localPlan R).first_trees.choose_spec

def contactTotal (B : L.BasisList) := ∑ R, R.price*(B R).contactCount

theorem completion_le (B : L.BasisList) : L.completionTotal B ≤ L.termRank :=
  sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ((B R).residual_bound hx)
    (d.positive R.level).le

theorem counted_total (hq : ∀ R, (L.localPlan R).Full)
    {B : L.BasisList} (hp : L.FirstPlan B) {T : L.ForestList} (useT : L.Uses B T) :
    L.fixedLoss B ≤ L.awardTotal T + L.QO + L.HO + L.QC +
      2*Incidence.paperPolicy.f*L.contactTotal B := by
  rw [fixedLoss,awardTotal,QO,HO,sumFinal,QC,contactTotal,mul_sum,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm (2*Incidence.paperPolicy.f),← mul_add,← mul_add,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((B R).counted hx (hq R) (hp R) (useT.spans R) (useT.contains R)) (d.positive R.level).le

def residualPrize (B : L.BasisList) :=
  L.QO + L.HO + L.QC + 2*Incidence.paperPolicy.f*L.contactTotal B

def balance : ℝ := rate-(Column.rho:ℝ)
theorem balance_pos : 0 < balance := by norm_num [balance,rate,Column.rho]

theorem fixed_counted (hn : 3 ≤ n) (hc : IsMetric c) {K : Labels n}
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) {B : L.BasisList}
    (hp : L.FirstPlan B) :
    balance*L.fixedLoss B ≤ 3/2*lpCost c x - tourOpt c + L.drag K -
        L.profitTotal + rate*L.residualPrize B := by
  obtain ⟨T,hT,h⟩ := L.searched_tour hn hc ht full B
  have h₁ := tourOpt_le hc h
  rw [excessCost] at h₁
  unfold balance residualPrize
  linarith only [h₁,mul_le_mul_of_nonneg_left (L.counted_total full hp hT) rate_pos.le]

def countBound (K : Labels n) (B : L.BasisList) :=
  2*Nsites L + L.missing/2 + L.termRank +
    (3/2*lpCost c x - tourOpt c + L.drag K - L.profitTotal + rate*L.residualPrize B) / balance

theorem counted_path (hn : 3 ≤ n) (hc : IsMetric c) {K : Labels n}
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (A : TreeFamily L)
    (hp : L.FirstPlan A.block) :
    (A.links hc ht).path ≤ L.countBound K A.block := by
  have h := L.fixed_counted hn hc ht full hp
  rw [mul_comm] at h
  rw [countBound]
  linarith only [L.path_funds hc ht A,L.completion_le A.block,(le_div_iff₀ balance_pos).mpr h]

end Schedules

end Reservations.Bands
