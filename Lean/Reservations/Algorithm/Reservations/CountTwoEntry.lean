import Reservations.CountTailBound

/-!
# The exceptional count-two outcome

With no distinguished success and exactly two successes in the rest,
the active coordinates are 3 and 4. Write x and y for their masses
and z for the inactive mass. The basis restriction gives 2x ≤ z.
The bound xy ≤ 0.2(x+y)² + 0.1(x+y)z follows by averaging the two
bounds xy ≤ (x+y)²/4 and xy ≤ (x+y)z/2.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Count
open Finset MatrixLaw PanelChart
open MatrixCorner (u u_sum u_nonneg)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

private theorem full_diagonal (Z : Fin 8 → ℕ) (hZ : ∀ j, Z j ≤ 1) (h7 : Z 7 = 0) {N : ℕ}
    (ch : ℕ → ℝ) (hc2 : 0 ≤ ch (N + 2))
    (w : Fin 8 → ℝ) :
    ∑ j, ∑ k, w j * (if j ≠ k ∨ j = 7 then ch (2 + N - Z j - Z k) else 0) * w k ≤
      ch N * ((∑ j, w j * Z j)^2 - (∑ j, w j ^ 2 * (Z j : ℝ))) +
        2 * ch (N + 1) * (∑ j, w j * Z j) * (∑ j, w j * (1 - (Z j : ℝ))) +
        ch (N + 2) * (∑ j, w j * (1 - (Z j : ℝ)))^2 := by
  set zr : Fin 8 → ℝ := fun j => (Z j : ℝ) with hzr
  have hz01 : ∀ j, zr j = 0 ∨ zr j = 1 := fun j => by
    have := hZ j
    interval_cases h : Z j <;> simp [hzr, h]
  set W : Fin 8 → Fin 8 → ℝ := fun j k => ch N * zr j * zr k +
    ch (N + 1) * (zr j * (1 - zr k) + (1 - zr j) * zr k) + ch (N + 2) * (1 - zr j) * (1 - zr k)
    with hWdef
  have hW : ∀ j k, ch (2 + N - Z j - Z k) = W j k := by
    intro j k
    have hj := hZ j
    have hk := hZ k
    simp only [hWdef, hzr]
    interval_cases hzj : Z j <;> interval_cases hzk : Z k
    · rw [show 2 + N - 0 - 0 = N + 2 by omega]; push_cast; ring
    · rw [show 2 + N - 0 - 1 = N + 1 by omega]; push_cast; ring
    · rw [show 2 + N - 1 - 0 = N + 1 by omega]; push_cast; ring
    · rw [show 2 + N - 1 - 1 = N by omega]; push_cast; ring
  have hsplit : ∀ j k, w j * (if j ≠ k ∨ j = 7 then ch (2 + N - Z j - Z k) else 0) * w k =
      w j * W j k * w k - (if j = k ∧ j ≠ 7 then w j * W j k * w k else 0) := by
    intro j k
    rw [hW]
    by_cases h : j ≠ k ∨ j = 7
    · rw [ite_eq_left h, ite_eq_right (by tauto)]; ring
    · rw [ite_eq_right h, ite_eq_left (by tauto)]; ring
  simp only [hsplit, sum_sub_distrib]
  set x := ∑ j, w j * zr j with hx
  set y := ∑ j, w j * (1 - zr j) with hy
  have hfull : ∑ j, ∑ k, w j * W j k * w k =
      ch N * (x * x) + ch (N + 1) * (x * y + y * x) + ch (N + 2) * (y * y) := by
    rw [hx, hy]
    simp only [sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [hWdef]; ring
  -- the diagonal deduction
  have hdiag : ch N * ∑ j, w j ^ 2 * zr j ≤
      ∑ j, ∑ k, (if j = k ∧ j ≠ 7 then w j * W j k * w k else 0) := by
    have e : ∀ j, (∑ k, (if j = k ∧ j ≠ 7 then w j * W j k * w k else 0)) =
        if j ≠ 7 then w j * W j j * w j else 0 := by
      intro j
      by_cases h7' : j = 7
      · subst h7'; simp
      · rw [ite_eq_left h7', sum_eq_single j]
        · rw [ite_eq_left ⟨rfl, h7'⟩]
        · intro k _ hk; rw [ite_eq_right (by tauto)]
        · intro h; exact absurd (mem_univ j) h
    simp only [e]
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases h7' : j = 7
    · subst h7'
      have : zr 7 = 0 := by simp [hzr, h7]
      rw [ite_eq_right (not_not.mpr rfl), this]; simp
    · rw [ite_eq_left h7']
      simp only [hWdef]
      rcases hz01 j with h | h <;> rw [h] <;> nlinarith [sq_nonneg (w j), hc2]
  rw [hfull]
  linarith only [hdiag]

abbrev twoOut : Out := (false,false,false,2)

theorem two_active (j : Fin 8) :
    succ twoOut j = if j = 3 ∨ j = 4 then 1 else 0 := by fin_cases j <;> rfl

theorem two_pair {r M a : ℝ} (hr : 0 ≤ r ∧ r ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hm : 2.60 ≤ M) (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hz1 : ∑ i,z i = 1) :
    let t := u z 3 + u z 4
    (∑ j, ∑ k, u z j * chg r 0.20 (1/30) M a twoOut j k * u z k) ≤ 0.22-0.02*t := by
  intro t
  let c := Single.charge r 0.20 (1/30) M a
  have H := full_diagonal (succ twoOut) (succ_le_one twoOut) (succ_seven twoOut)
    (N:=2) c (Mean.charge_nonneg hr ha.1 (2+2)) (u z)
  have hh : (∑ j, u z j * (succ twoOut j : ℝ)) = t := by
    norm_num [two_active,Fin.sum_univ_eight,t]
  have hy : (∑ j, u z j * (1 - (succ twoOut j : ℝ))) = 1-t := by
    simp only [mul_sub,mul_one,sum_sub_distrib,u_sum,hz1,hh]
  have hs : (∑ j, u z j ^ 2 * (succ twoOut j : ℝ)) = u z 3^2 + u z 4^2 := by
    norm_num [two_active,Fin.sum_univ_eight]
  rw [hh,hy,hs,show t^2-(u z 3^2+u z 4^2) = 2*(u z 3*u z 4) by unfold t;ring] at H
  refine H.trans ?_
  have hu := u_nonneg hz
  have h₀ : 0 ≤ t := add_nonneg (hu 3) (hu 4)
  have ht : 2*u z 3 ≤ 1-t := by
    simp only [Fin.sum_univ_eight] at hz1
    norm_num [t,u]
    linarith [hz 0,hz 1,hz 2,hz 5,hz 6,hz 7]
  have ht' := (mul_nonneg (by norm_num) (hu 3)).trans ht
  have hf : u z 3*u z 4 ≤ 0.2*t^2 + 0.1*t*(1-t) := by
    have h₁ : 4*(u z 3*u z 4) ≤ t^2 := by unfold t;linarith only [sq_nonneg (u z 3-u z 4)]
    have h₂ : 2*(u z 3*u z 4) ≤ t*(1-t) := by
      unfold t at ht ⊢
      linarith only [mul_le_mul_of_nonneg_right ht (hu 4),mul_nonneg (hu 3) ht']
    linarith only [h₁,h₂]
  have c2 : c 2 ≤ 1/2 := charge_le_half (by norm_num) (by norm_num) ha.1 _
  obtain ⟨c3,c4⟩ := (charge_bounds (M:=M) (r:=r) ha).2.2 hm
  change c 3 ≤ 0.15 at c3
  change c 4 ≤ 0.2175 at c4
  have ht1 : t ≤ 1 := sub_nonneg.mp ht'
  norm_num
  linarith only [hf,mul_le_mul_of_nonneg_right c2 (mul_nonneg (hu 3) (hu 4)),
    mul_le_mul_of_nonneg_right c3 (mul_nonneg h₀ ht'),
    mul_le_mul_of_nonneg_right c4 (sq_nonneg (1-t)),mul_nonneg h₀ ht',sq_nonneg (1-t)]

end Reservations.Exterior.CertKernel.Count
