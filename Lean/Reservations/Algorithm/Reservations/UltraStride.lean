import Reservations.UltraStep

/-! ## Identifying the row and column words of a pivot -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option exponentiation.threshold 300

theorem stride_sum (s : ℕ) (L : ℕ → ℕ) (i n : ℕ) :
    stride s L i n = ∑ j ∈ range n, L (i+j) * R^(s*j) := by
  induction n generalizing i with
  | zero => simp [stride]
  | succ n ih =>
    cases n with
    | zero => simp [stride]
    | succ n =>
      rw [stride,sum_range_succ',ih]
      simp only [Nat.add_zero,Nat.mul_zero,pow_zero,mul_one]
      change L i + ((∑ j ∈ range (n+1), L (i+1+j) * R^(s*j)) <<< (272*s)) = _
      rw [Nat.shiftLeft_eq,pow_mul,←show R = 2^272 from rfl,sum_mul,add_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show i+1+j = i+(j+1) by omega,Nat.mul_add,Nat.mul_one,pow_add,mul_assoc]

theorem stride_as {t n : ℕ} {L : ℕ → ℕ} (ht : t+n=7) (hl : ∀ i, i ≤ t → L i = 0)
    (s : ℕ) :
    stride s L (t+1) n * R^(s*(t+1)) = ∑ j ∈ range 8, L j * R^(s*j) := by
  rw [stride_sum,sum_mul,show 8 = t+1+n by omega,sum_range_add]
  have e : ∑ j ∈ range (t+1), L j * R^(s*j) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hl i (Nat.le_of_lt_succ (mem_range.mp hi)),zero_mul]
  rw [e,zero_add]
  apply sum_congr rfl
  intro j _
  rw [Nat.mul_add s (t+1) j,Nat.add_comm (s*(t+1)),pow_add,mul_assoc]

theorem outer_stride {t n : ℕ} {L : ℕ → ℕ} (ht : t+n=7) (hl : ∀ i, i ≤ t → L i = 0) :
    (stride 1 L (t+1) n <<< (272*(9*(t+1)))) * stride 8 L (t+1) n =
        tab (fun i j => L i * L j) := by
  rw [Nat.shiftLeft_eq,pow_mul,←show R=2^272 from rfl,←tab_outer L L]
  have e := stride_as ht hl 1
  simp only [one_mul] at e
  rw [←e,←stride_as ht hl 8, show 9*(t+1)=t+1+8*(t+1) by omega,pow_add]
  ring

theorem packedLoss_eq {t p i : ℕ} {X : Grid} (ht : t < 8) (hi : i < 8)
    (hb : Bounded X band) : packedLoss t p (tab X) i = loss t p X i := by
  unfold packedLoss loss coeff
  rw [extract_tab hb ht hi]
  rfl

theorem packedLoss_low {t p a i : ℕ} (hi : i ≤ t) : packedLoss t p a i = 0 :=
  ite_eq_right (not_lt.mpr hi)

theorem stride_zero {t p n a : ℕ} (ht : t+n=7)
    (h : stride 1 (packedLoss t p a) (t+1) n = 0) :
    ∀ i, i < 8 → packedLoss t p a i = 0 := by
  have e := stride_as (L:=packedLoss t p a) ht (fun i hi => packedLoss_low hi) 1
  simp only [h,zero_mul,one_mul] at e
  intro i hi
  have e' := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e.symm i (mem_range.mpr hi)
  exact (mul_eq_zero.mp e').resolve_right (pow_ne_zero _ (ne_of_gt r_pos))
end Reservations.Exterior.CertKernel.Ultra
