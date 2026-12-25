import Reservations.RefinedCount
import Reservations.MeanPrices

/-!
# Counts at least three

After deducting the successful diagonals, the pair form is bounded
by 3/16 for all means and by 1/6 for means at least 2.60.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Count
open Finset MatrixLaw PanelChart
open MatrixCorner (u u_sum u_nonneg)
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

def rate (M : ℝ) := if 2.60 ≤ M then (1:ℝ)/6 else 3/16

theorem charge_bounds {M a r : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) :
    let c := Single.charge r 0.20 (1/30) M a
    c 3 ≤ 1/6 ∧ c 4 ≤ 1/4 ∧ (2.60 ≤ M → c 3 ≤ 0.15 ∧ c 4 ≤ 0.2175) := by
  intro c
  refine ⟨?_,charge_le_quarter (by norm_num) (by norm_num) ha.1 (by decide),?_⟩
  · norm_num [c,Single.charge,Single.d3,Single.three]
    linarith [le_max_left (0:ℝ) (min M 1.75-a)]
  · intro hm
    have hlo : 0 ≤ 1-a := by linarith [ha.2]
    have hh : 0 ≤ 1.75-a := by linarith [ha.2]
    have h₁ : min M 1.75 = 1.75 := min_eq_right (by linarith)
    have h₂ : min M 2 = 2 := min_eq_right (by linarith)
    have h₃ : min M 2.60 = 2.60 := min_eq_right hm
    simp only [c,Single.charge,Single.d3,Single.d4,Single.three,Single.price4,Single.four,
      Single.unspent,h₁,h₂,h₃,max_eq_right hh,show (2:ℝ)-1=1 by norm_num,max_eq_right hlo]
    norm_num
    constructor <;> nlinarith [ha.1,ha.2]

theorem scalar {M a r : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (N : ℕ) (hN : N ≤ 4) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let c := Single.charge r 0.20 (1/30) M a
    c N * (x^2-x^2/N) + 2*c (N+1)*x*y + c (N+2)*y^2 ≤
      (if 3 ≤ N then rate M else 1) * (x+y)^2 := by
  intro c
  have h5 : c 5 = 1/8 := by norm_num [c,Single.charge,Single.pairCharge]
  have h6 : c 6 = 1/6 := by norm_num [c,Single.charge,Single.pairCharge]
  have hxy := mul_nonneg hx hy
  obtain ⟨h₃,h₄,hs⟩ := charge_bounds (M:=M) (r:=r) ha
  change c 3 ≤ 1/6 at h₃
  change c 4 ≤ 1/4 at h₄
  by_cases h : 3 ≤ N
  · rw [ite_eq_left h]
    by_cases hm : 2.60 ≤ M
    · obtain ⟨hq,hp⟩ := hs hm
      change c 3 ≤ 0.15 at hq
      change c 4 ≤ 0.2175 at hp
      interval_cases N <;> simp only [rate,hm,ite_true] <;> norm_num [h5,h6] <;>
        linarith only [sq_nonneg (80*x-61*y),mul_le_mul_of_nonneg_right hq (sq_nonneg x),
          mul_le_mul_of_nonneg_right hp (sq_nonneg x),mul_le_mul_of_nonneg_right hp hxy,
          sq_nonneg x,sq_nonneg y,hxy]
    · interval_cases N <;> simp only [rate,hm,ite_false] <;> norm_num [h5,h6] <;>
        linarith only [sq_nonneg (x-y),mul_le_mul_of_nonneg_right h₃ (sq_nonneg x),
          mul_le_mul_of_nonneg_right h₄ (sq_nonneg x),mul_le_mul_of_nonneg_right h₄ hxy,
          sq_nonneg x,sq_nonneg y,hxy]
  · rw [ite_eq_right h]
    have hl (j : ℕ) : c j ≤ 1/2 := charge_le_half (by norm_num) (by norm_num) ha.1 j
    have h₀ : 0 ≤ x^2-x^2/N := by
      have : N ≤ 2 := by omega
      interval_cases N <;> norm_num <;> nlinarith
    linarith only [mul_le_mul_of_nonneg_right (hl N) h₀,
      mul_le_mul_of_nonneg_right (hl (N+1)) hxy,mul_le_mul_of_nonneg_right (hl (N+2)) (sq_nonneg y),
      sq_nonneg x,sq_nonneg y,div_nonneg (sq_nonneg x) (Nat.cast_nonneg (α:=ℝ) N),hxy]

theorem high_form {v : Knot} (hv : Mean.Safe v) (ha : v.a ≤ 1)
    (M : ℝ) (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1)
    (o : Out) (ho : 3 ≤ cnt o) :
    bilinear z (physical v M o) ≤ v.b * rate M + v.r^3/3 := by
  let r := if v.ramp then 0 else v.r
  have hr : 0 ≤ v.r ∧ v.r ≤ 1 := ⟨hv.2.1.1,by linarith only [hv.2.1.2]⟩
  have hr' : 0 ≤ r ∧ r ≤ 1 := by unfold r;split; exacts [⟨le_rfl,zero_le_one⟩,hr]
  have hp := RefinedCount.chg_refined (r:=r) (M:=M) (R:=0.20) (c:=1/30)
    (by norm_num) (by norm_num) hv.2.2.1 hr' (fun N => if 3 ≤ N then rate M else 1)
    (scalar ⟨hv.2.2.1,ha⟩) (by
      intro N hN
      simp only [ite_eq_left (show 3 ≤ N by omega),rate]
      split <;> norm_num) o hz
  rw [ite_eq_left ho,hz1,one_pow,mul_one] at hp
  have hlen (j : Fin 8) : len v.r o j ≤ v.r^3/3 := by
    refine (len_le_star hr o j).trans ?_
    have h3 : Single.lengthCharge v.r 3 = v.r^3/3 := by norm_num [Single.lengthCharge]
    have h4 := length_succ_le hr (by decide : 1 ≤ 3)
    have h5 := length_succ_le hr (by decide : 1 ≤ 4)
    unfold lenStar
    split_ifs with a b
    · omega
    · have h : cnt o = 3 ∨ cnt o = 4 := by omega
      rcases h with h|h <;> rw [h]
      · exact h3.le
      · exact h4.trans_eq h3
    · exact (h5.trans h4).trans_eq h3
  have hu := (u_sum z).trans hz1
  have hl : ∑ j, u z j * len v.r o j ≤ v.r^3/3 := by
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlen j) (u_nonneg hz j)).trans ?_
    rw [← sum_mul,hu,one_mul]
  simp only [physical_eq,form_split,zero_mul,zero_add,hu,one_mul]
  unfold r at hp
  linarith only [hl,mul_le_mul_of_nonneg_left hp hv.1.1]

end Reservations.Exterior.CertKernel.Count
