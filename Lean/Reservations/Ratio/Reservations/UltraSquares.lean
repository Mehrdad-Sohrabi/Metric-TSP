import Reservations.UltraDominance

/-! ## Nonnegative forms from the packed row test -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def form (X : Grid) (p t n : ℕ) (i j : Fin n) : ℝ := (p:ℝ) - X (t+i) (t+j)

theorem dd_square {n : ℕ} (L : Fin n → Fin n → ℝ) (hl : ∀ i j, 0 ≤ L i j)
    (hs : ∀ i j, L i j = L j i) :
    Copos (fun i j => (if i = j then ∑ k, L i k else 0) - L i j) := by
  intro z _
  let q (i j : Fin n) := (z i ^ 2 - z i * z j) * L i j
  have e :
      qform (fun i j => (if i = j then ∑ k, L i k else 0) - L i j) z =
      ∑ i, ∑ j, q i j := by
    apply sum_congr rfl
    intro i _
    simp only [mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,
      q,sub_mul,← mul_sum,sq]
  rw [e]
  have h : 0 ≤ ∑ i, ∑ j, (q i j + q j i) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    unfold q
    rw [hs j i]
    nlinarith only [mul_nonneg (sq_nonneg (z i-z j)) (hl i j)]
  simp only [sum_add_distrib] at h
  have h' : (∑ i, ∑ j, q j i) = ∑ i, ∑ j, q i j := sum_comm
  rw [h'] at h
  linarith only [h]

theorem dd_sound {X : Grid} {p : ℕ} (h : Small X) (hs : Sym X) (hp : p ≤ tiny)
    (pass : dd p (tab X) = true) : Copos (form X p 0 8) := by
  let L (i j : Fin 8) : ℝ := ↑(neg X p i j)
  have hl (i j) : 0 ≤ L i j := Nat.cast_nonneg _
  have hsym (i j : Fin 8) : L i j = L j i := by
    dsimp only [L,neg]
    rw [hs i j i.isLt j.isLt]
  have e := dd_square L hl hsym
  intro z hz
  apply le_trans (e z hz)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hz i) (hz j))
  simp only [form,Nat.zero_add]
  by_cases a : i = j
  · subst j
    rw [ite_eq_left rfl]
    have le := diag_test h hp pass i i.isLt
    have le' : (X i i:ℝ) + ↑(rowSum (neg X p) i) ≤ p := by exact_mod_cast le
    have s : (rowSum (neg X p) i : ℝ) = ∑ j, L i j := by
      rw [rowSum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    rw [s] at le'
    linarith only [le',hl i i]
  · rw [ite_eq_right a]
    have le : (X i j:ℝ) ≤ p + L i j := by
      dsimp only [L,neg]
      exact_mod_cast (show X i j ≤ p + (X i j - p) by omega)
    linarith only [le]

end Reservations.Exterior.CertKernel.Ultra
