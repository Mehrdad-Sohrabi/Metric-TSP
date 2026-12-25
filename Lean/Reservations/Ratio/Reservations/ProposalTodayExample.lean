import Reservations.ProposalTodayActivation

/-!
# Why the assigned multiplier cannot be dropped in §8

This is an example in the scalar parameter domain only. It rules out
trying to pay every activated entry as an ordinary entry. It does not
assert the existence of a tree realizing the parameters.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Column Assigned Real
set_option maxHeartbeats 4700000
set_option maxRecDepth 16000

def chartFailure (e b : ℝ) : Prop :=
  ∃ u T t l : ℝ, 0 ≤ e ∧ e ≤ 0.24 ∧ e < u ∧ u ≤ 1/2 ∧
    0 ≤ T ∧ T < u-e ∧ 0 < t ∧ t ≤ u-T-e ∧ 0 ≤ l ∧ l ≤ 1.5*e ∧
    (K:ℝ)*min (factorI e u T) (factorY e u T) < b ∧
    (K:ℝ)*min (priceI e u T (correction e)) (priceY e u T)*t <
      b*t+(K:ℝ)*exp (-1)*l

private theorem max_h (z : ℝ) : (K:ℝ)*h z ≤ 1.26 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ Kpos.le) leak_bound
  unfold h
  exact (mul_le_mul_of_nonneg_right (show z ≤ exp (z-1) by
    linarith only [add_one_le_exp (z-1)]) (exp_pos _).le).trans_eq
      (by rw [←exp_add,show z-1+ -z = -1 by ring])

theorem assigned_fifth : (Sites.Low.assignedCoeff 0.20:ℝ) = 0.76264 := by
  rw [show Sites.Low.assignedCoeff 0.20 = 0.76264 by decide +kernel]
  norm_num

theorem fifth_prices :
    (K:ℝ)*factorY 0.20 0.5 0 < 0.76264 ∧ (K:ℝ)*priceY 0.20 0.5 0 < 0.76264 := by
  have raw : factorY 0.20 0.5 0 = 0.9909*(h 0.5+h 0.6)*0.30 := by
    norm_num [factorY,factor,weight,margin1,prob,firstW,baseW,retention]
  have alt : priceY 0.20 0.5 0 = 0.9909*(h 0.5+h 0.6)*0.30 := by
    norm_num [priceY,factor,weight,prob,firstW,baseW,retention]
  rw [raw,alt]
  constructor <;> linarith only [max_h 0.5,max_h 0.6]

theorem assigned_obstruction : chartFailure 0.20 (Sites.Low.assignedCoeff 0.20) := by
  rw [assigned_fifth]
  refine ⟨0.5,0,0.30,0,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) Kpos.le).trans_lt fifth_prices.1
  rw [mul_zero,add_zero]
  exact mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) Kpos.le).trans_lt fifth_prices.2)
    (by norm_num)

theorem fifth_remainder :
    0 < max 0 ((Sites.Low.assignedCoeff 0.20:ℝ)*(min 1 (154*0.20)*0.30) -
      (K:ℝ)*guaranteed 0.20 0.5 0 0 0.30) := by
  rw [assigned_fifth,min_eq_left (by norm_num),one_mul]
  apply lt_max_of_lt_right
  rw [sub_pos]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) Kpos.le) ?_
  rw [mul_zero,sub_zero,mul_max_of_nonneg _ _ Kpos.le]
  exact max_lt (by linarith only [fifth_prices.1]) (by linarith only [fifth_prices.2])

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.assigned_obstruction
#print axioms Reservations.Exterior.Proposals.Small.Survivor.fifth_remainder
