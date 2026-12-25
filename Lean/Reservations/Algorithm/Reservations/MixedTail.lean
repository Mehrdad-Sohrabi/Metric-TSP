import Reservations.RefinedCount
import Reservations.MixedTarget
import Reservations.MixedInputs

/-!
# Counts at least three

After deducting the successful diagonals, the pair form is bounded
by 3/16 for all means.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open Finset MatrixLaw PanelChart
open MatrixCorner (u u_sum u_nonneg)
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000


def rate (_M : ℝ) := (3:ℝ)/16

def SafePrice (v : Knot) : Prop :=
  0 ≤ v.b ∧ (0 ≤ v.r ∧ v.r ≤ 1) ∧ (0 ≤ v.a ∧ v.a ≤ 1) ∧
    0 ≤ priceAt v 2 ∧ priceAt v 2 + 2.4*(v.b*(3/16)+v.r^3/3) ≤ 1-0.001

theorem prices {t : Spec × Endpoint} (ht : t ∈ inputs) : SafePrice (decodeM t.1) := by
  have H : ∀ p ∈ inputs, SafePrice (decodeM p.1) := by
    simp only [inputs,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const]
    norm_num [SafePrice,decodeM,priceAt,price,spec00,spec01,spec02,spec03,spec04,spec05,spec06,spec07,spec08,spec09,spec10,spec11,spec12,spec13,spec14,spec15,spec16,spec17,spec18,spec19,spec20,spec21]
  exact H t ht

theorem tail_price {v : Knot} (safe : SafePrice v) {P m M : ℝ}
    (hp : 2 ≤ P ∧ P ≤ 2.4) (hm : 0 ≤ m ∧ m ≤ P) :
    0.001 ≤ P - m*priceAt v P - P*m*(v.b*rate M + v.r^3/3) := by
  obtain ⟨hb,⟨hr,_⟩,_,hh,h⟩ := safe
  let B := v.b*(3/16)+v.r^3/3
  have hp' : 0 ≤ P := by linarith only [hp.1]
  have hB : 0 ≤ B := by unfold B; positivity
  have hc : priceAt v P + P*B ≤ 1-0.001 := by
    exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hp.2 hB)).trans h
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm.2 hB) hp'
  have hh' : 0 ≤ priceAt v P := hh
  change 0.001 ≤ P - m*priceAt v P - P*m*B
  linarith only [hp.1,hu,mul_le_mul_of_nonneg_left hc hp',mul_le_mul_of_nonneg_right hm.2 hh']

theorem charge_bounds {M a r : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) :
    let c := Single.charge r 0.275 (1/20) M a
    c 3 ≤ 1/6 ∧ c 4 ≤ 1/4 := by
  intro c
  refine ⟨?_,charge_le_quarter (by norm_num) (by norm_num) ha.1 (by decide)⟩
  norm_num [c,Single.charge,Single.d3,Single.three]
  linarith [le_max_left (0:ℝ) (min M 1.75-a)]

theorem scalar {M a r : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (N : ℕ) (hN : N ≤ 4) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let c := Single.charge r 0.275 (1/20) M a
    c N * (x^2-x^2/N) + 2*c (N+1)*x*y + c (N+2)*y^2 ≤
      (if 3 ≤ N then rate M else 1) * (x+y)^2 := by
  intro c
  have h5 : c 5 = 1/8 := by norm_num [c,Single.charge,Single.pairCharge]
  have h6 : c 6 = 1/6 := by norm_num [c,Single.charge,Single.pairCharge]
  have hxy := mul_nonneg hx hy
  obtain ⟨h₃,h₄⟩ := charge_bounds (M:=M) (r:=r) ha
  change c 3 ≤ 1/6 at h₃
  change c 4 ≤ 1/4 at h₄
  by_cases h : 3 ≤ N
  · rw [ite_eq_left h]
    interval_cases N <;> simp only [rate] <;> norm_num [h5,h6] <;>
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

theorem high_form {v : Knot} (hv : SafePrice v)
    (M : ℝ) (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1)
    (o : Out) (ho : 3 ≤ cnt o) :
    bilinear z (physical v M o) ≤ v.b * rate M + v.r^3/3 := by
  let r := if v.ramp then 0 else v.r
  have hr : 0 ≤ v.r ∧ v.r ≤ 1 := ⟨hv.2.1.1,by linarith only [hv.2.1.2]⟩
  have hr' : 0 ≤ r ∧ r ≤ 1 := by unfold r;split; exacts [⟨le_rfl,zero_le_one⟩,hr]
  have hp := RefinedCount.chg_refined (r:=r) (M:=M) (R:=0.275) (c:=1/20)
    (by norm_num) (by norm_num) hv.2.2.1.1 hr' (fun N => if 3 ≤ N then rate M else 1)
    (scalar hv.2.2.1) (by
      intro N hN
      simp only [ite_eq_left (show 3 ≤ N by omega),rate]
      norm_num) o hz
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
  linarith only [hl,mul_le_mul_of_nonneg_left hp hv.1]

theorem tail_payoff {v : Knot} (hs : SafePrice v)
    {s : ℕ} {M d q₂ q₃ : ℝ} (h : Sample 0 s M d q₂ q₃)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1)
    (j : Fin 6) (hj : 3 ≤ j.val) :
    0 ≤ payoff v M (meshExit 0 s q₂ q₃) (meshMean 0 s d q₂ q₃) d q₂ q₃ z j := by
  let P := meshExit 0 s q₂ q₃
  let m := meshMean 0 s d q₂ q₃
  let F := fun o => bilinear z (physical v M o)
  let B := v.b * rate M + v.r^3/3
  have H : 2 ≤ P ∧ P ≤ 2.4 := ⟨le_max_left _ _,max_le (by norm_num) h.pressure⟩
  have Hm : m ≤ M+0.01 := by unfold m;linarith only [(abs_le.mp h.close).2]
  have H₀ : 0 ≤ m := by unfold m;linarith only [(abs_le.mp h.close).1,h.dense]
  have H₁ : m ≤ P := by
    unfold m P meshMean meshExit
    exact le_max_of_le_right (by linarith [h.hd.1])
  have W (b : Recip.Side) : 0 ≤ Recip.wt d q₂ q₃ b := by
    unfold Recip.wt
    exact mul_nonneg (mul_nonneg (by split <;> linarith [h.hd.1,h.hd.2])
      (by split <;> linarith [h.h₃,h.h₃₂,h.h₂])) (by split <;> linarith [h.h₃,h.h₃₂,h.h₂])
  have HF (b : Recip.Side) : F (Recip.outcomes (j,b)) ≤ B := by
    apply high_form hs M z hz hz1
    change 3 ≤ MatrixCorner.ind b.1 + MatrixCorner.ind b.2.1 + MatrixCorner.ind b.2.2 + j.val
    omega
  have hi : Recip.inner d q₂ q₃ F j ≤ B := by
    refine le_trans (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (HF b) (W b)) ?_
    rw [← sum_mul,Recip.wt_sum,one_mul]
  have hne : j ≠ 0 := by intro h';subst j;exact (by decide : ¬ 3 ≤ (0:Fin 6).val) hj
  have hu := tail_price (M:=M) hs H ⟨H₀,H₁⟩
  change 0 ≤ P-m*priceAt v P-0.001-Recip.cost P m d q₂ q₃ F j
  rw [Recip.cost,ite_eq_right hne,zero_add]
  unfold B at hi
  linarith only [hu,mul_le_mul_of_nonneg_left hi
    (mul_nonneg (by linarith only [H.1] : 0 ≤ P) H₀)]

end Reservations.Exterior.CertKernel.Mixed
