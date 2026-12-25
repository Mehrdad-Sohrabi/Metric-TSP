import Reservations.MixedInputs
import Reservations.MixedHeadEndpoints
import Reservations.MixedScalar
import Reservations.MeanCharge

/-! The mixed charge is bounded by the sum of the length rate and
half the pair coefficient. The joint bound matters for the last knots. -/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open Finset PanelChart
open MatrixCorner (u u_sum u_nonneg)
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500

theorem table_decode : MixedChart.table.drop 2 = inputs.map (fun p => decodeM p.1) := by
  norm_num [MixedChart.table,inputs,List.drop,decodeM,spec00,spec01,spec02,spec03,spec04,spec05,spec06,spec07,spec08,spec09,spec10,spec11,spec12,spec13,spec14,spec15,spec16,spec17,spec18,spec19,spec20,spec21]

def Safe (v : Knot) : Prop :=
  (0 ≤ v.b ∧ v.b ≤ 1) ∧ (0 ≤ v.r ∧ v.r ≤ 0.275) ∧ 0 ≤ v.a ∧
    (0 ≤ v.w ∧ v.w ≤ 1) ∧ (0 ≤ v.bonus ∧ v.bonus ≤ 0.10) ∧ v.b/2 + v.r ≤ 0.70

theorem safe_table {v : Knot} (hv : v ∈ MixedChart.table.drop 2) : Safe v := by
  simp only [MixedChart.table,List.drop,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Safe]

theorem charge_nonneg {r M a : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ Single.charge r 0.275 (1/20) M a n := by
  unfold Single.charge Single.pairCharge
  split_ifs
  · unfold Single.d3 Single.three
    have hx : max 0 (min M 1.75-a) ≤ 1.75 :=
      max_le (by norm_num) (by linarith [min_le_right M (1.75:ℝ)])
    linarith
  · have hu : 0 < Single.four M := lt_of_lt_of_le (by norm_num) (ChargeMono.four_ge _)
    have hx : 0 ≤ Single.price4 M a := by unfold Single.price4; positivity
    unfold Single.d4
    linarith
  · have hu := pow_le_pow_left₀ hr.1 hr.2 2
    linarith
  · positivity

theorem length_bound {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 0.275) (n : ℕ) :
    0 ≤ Single.lengthCharge r n ∧ Single.lengthCharge r n ≤ r := by
  cases n with
  | zero => simpa [Single.lengthCharge] using hr.1
  | succ n =>
    have hl : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
    have hp := pow_le_one₀ hr.1 (by linarith [hr.2] : r ≤ 1) (n:=n)
    unfold Single.lengthCharge
    have hn := hr.1
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity),pow_succ]
    nlinarith [hr.2]

theorem physical_range {v : Knot} (hv : Safe v) (M : ℝ) (o : MatrixLaw.Out)
    (i j : Fin 8) : 0 ≤ charged v M o i j ∧ charged v M o i j ≤ 0.70 := by
  obtain ⟨hb,hr,ha,_,_,bound⟩ := hv
  have hl (i : Fin 8) : 0 ≤ MatrixLaw.len v.r o i ∧ MatrixLaw.len v.r o i ≤ v.r := by
    unfold MatrixLaw.len
    split <;> exact length_bound hr _
  have he : 0 ≤ (if v.ramp then 0 else v.r) ∧ (if v.ramp then 0 else v.r) ≤ 1 := by
    split
    · norm_num
    · exact ⟨hr.1,hr.2.trans (by norm_num)⟩
  have hc : 0 ≤ MatrixLaw.chg (if v.ramp then 0 else v.r) 0.275 (1/20) M v.a o i j ∧
      MatrixLaw.chg (if v.ramp then 0 else v.r) 0.275 (1/20) M v.a o i j ≤ 1/2 := by
    generalize h : (if v.ramp then (0:ℝ) else v.r) = p at he ⊢
    unfold MatrixLaw.chg
    split_ifs
    · norm_num
    · exact ⟨charge_nonneg he ha _,
        MatrixLaw.charge_le_half (by norm_num) (by norm_num) ha _⟩
    · norm_num
  unfold charged
  constructor <;> linarith only [(hl i).1,(hl i).2,(hl j).1,(hl j).2,mul_nonneg hb.1 hc.1,
    mul_le_mul_of_nonneg_left hc.2 hb.1,bound]

theorem bilinear_range {v : Knot} (hv : Safe v) (M : ℝ) (z : Fin 8 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1) (o : MatrixLaw.Out) :
    0 ≤ bilinear z (physical v M o) ∧ bilinear z (physical v M o) ≤ 0.70 := by
  rw [physical,transform_eq]
  constructor
  · exact sum_nonneg (fun i _ => sum_nonneg (fun j _ => mul_nonneg
      (mul_nonneg (u_nonneg hz i) (physical_range hv M o i j).1) (u_nonneg hz j)))
  · have hu : (∑ i, u z i) = 1 := (u_sum z).trans hz1
    calc
      _ ≤ ∑ i, ∑ j, u z i * 0.70 * u z j :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (physical_range hv M o i j).2 (u_nonneg hz i)) (u_nonneg hz j)
      _ = 0.70 := by simp only [← mul_sum,← sum_mul,hu,one_mul,mul_one]

end Reservations.Exterior.CertKernel.Mixed
