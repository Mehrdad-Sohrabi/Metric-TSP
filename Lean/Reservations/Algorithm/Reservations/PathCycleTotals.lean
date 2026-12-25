import Reservations.PathCycleRanks
import Reservations.PathCountTotal

/-! # The total cycle allowance includes just one global MST charge -/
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
def topAllowance (d : Bands c x) := ∑ R : d.Region, R.price * topExtra R
def finalExcess := L.sumFinal (fun _ U => cutSum x U - 2)
def cycleRefund := ∑ R, R.price * (L.localPlan R).innerRefund
def roomTotal (B : L.BasisList) := ∑ R, R.price * (B R).totalRoom
def pressures := ∑ R, R.price * (L.localPlan R).cyclePrice

theorem price_under_gap (hc : IsMetric c) (hx : x ∈ subtourLP n) {K : Labels n}
    (ht : IsKruskal (-c) K) (R : d.Region) :
    R.price ≤ lpCost c x - ∑ e ∈ K, c e := by
  have hp := R.purchases_card ht
  have h := R.two_children
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (R.purchases K).card)
  obtain ⟨hk,he,hi⟩ := (R.mem_buys.mp he).1
  have hl := (d.index_spec e he).1
  rw [hi] at hl
  refine hl.trans ?_
  linarith only [mst_edge_bound ht hc.nonneg hx hk]

theorem top_bound (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) {K : Labels n}
    (ht : IsKruskal (-c) K) (d : Bands c x) :
    topAllowance d ≤ 2*(lpCost c x - ∑ e ∈ K, c e) := by
  by_cases hp : ∃ R : d.Region, R.P = univ
  · obtain ⟨R,hR⟩ := hp
    rw [topAllowance,sum_eq_single_of_mem R (mem_univ _),topExtra,ite_eq_left hR,mul_comm]
    · exact mul_le_mul_of_nonneg_left (price_under_gap hc hx ht R) (by norm_num)
    intro S _ hne
    have hs : S.P ≠ univ := fun h => hne (Region.P_injective (h.trans hR.symm))
    simp [topExtra,hs]
  have no (R : d.Region) : R.P ≠ univ := fun h => hp ⟨R,h⟩
  obtain ⟨e,he⟩ : K.Nonempty := card_pos.mp (by rw [ht.1.2.1]; omega)
  simp only [topAllowance,topExtra,ite_eq_right (no _),mul_zero,sum_const_zero]
  linarith only [mst_edge_bound ht hc.nonneg hx he,hc.nonneg e]

theorem finalExcess_nn : 0 ≤ L.finalExcess := by
  exact sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
    (sum_nonneg fun _ hu => R.child_excess hx ((L.localPlan R).final_sub hu))

theorem refund_nn : 0 ≤ L.cycleRefund :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le ((L.localPlan R).innerRefund_nn hx)

theorem room_nonneg (B : L.BasisList) : 0 ≤ L.roomTotal B :=
  sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le ((B R).totalRoom_nn hx)

theorem pressure_price (hq : ∀ R, (L.localPlan R).Full) :
    L.pressures + L.cycleRefund ≤ 3*L.QC + L.HO + L.finalExcess + topAllowance d := by
  rw [pressures,cycleRefund,QC,HO,finalExcess,sumFinal,sumFinal,topAllowance,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm (3:ℝ),← mul_add,← mul_add,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left ((L.localPlan R).cycle_cap hx (hq R)) (d.positive R.level).le

theorem completion_price (B : L.BasisList) :
    L.completionTotal B + 0.43927*L.contactTotal B + L.roomTotal B ≤
      1.43927*L.termRank + 0.329*L.pressures := by
  rw [completionTotal,contactTotal,roomTotal,termRank,pressures,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm (1.43927:ℝ),mul_left_comm (0.43927:ℝ),mul_left_comm (0.329:ℝ),
    ← mul_add,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (B R).cycle_quote (d.positive R.level).le

end Schedules

end Reservations.Bands
