import Reservations.UltraGrid

/-! ## Computing all row sums with one multiplication -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 20000

theorem word_sums (n k : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ j ∈ range k, word n (f j)) = word n (fun i => ∑ j ∈ range k, f j i) := by
  induction k with
  | zero => simp [word_zero]
  | succ k ih => simp only [sum_range_succ,ih,word_add]

def delayed (d : ℕ) (X : Grid) (i : ℕ) :=
  if d ≤ i ∧ i < d+64 then X ((i-d)/8) ((i-d)%8) else 0

theorem delay_mul {d : ℕ} (hd : d ≤ 7) (X : Grid) :
    R^d * tab X = word 71 (delayed d X) := by
  rw [word_sum,show 71 = d + (71-d) by omega,sum_range_add]
  have h : ∑ i ∈ range d, delayed d X i * R^i = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [delayed,ite_eq_right (by have := mem_range.mp hi;omega),zero_mul]
  rw [h,zero_add,tab,word_sum,mul_sum]
  symm
  refine Eq.trans (sum_subset (range_mono (show 64 ≤ 71-d by omega))
    (f:=fun i => delayed d X (d+i) * R^(d+i)) ?_).symm ?_
  · intro i _ hi
    simp only [mem_range] at hi
    rw [delayed,ite_eq_right (by omega),zero_mul]
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [delayed,ite_eq_left (by omega),Nat.add_sub_cancel_left,pow_add]
    ring

theorem mask_sum : rowMask = ∑ j ∈ range 8, R^j := by
  simp only [sum_range_succ,sum_range_zero,zero_add]
  decide +kernel

theorem rev_sum : rowMask = ∑ j ∈ range 8, R^(7-j) := by
  simp only [sum_range_succ,sum_range_zero,zero_add]
  decide +kernel

theorem col_mask : colMask * mask = tab (fun _ j => if j = 0 then mask else 0) := by
  decide +kernel

theorem diagonal : diagH = tab (fun i j => if i = j then band else 0) := by
  decide +kernel

def rowSum (X : Grid) (i : ℕ) := ∑ j ∈ range 8, X i j

theorem row_le {X : Grid} (h : ∀ i j : ℕ, i < 8 → j < 8 → X i j ≤ tiny)
    {i : ℕ} (hi : i < 8) : rowSum X i ≤ 8*tiny := by
  have q : rowSum X i ≤ ∑ _ ∈ range 8, tiny := sum_le_sum fun j hj => h _ _ hi (mem_range.mp hj)
  simpa using q

def moving (X : Grid) (i : ℕ) := ∑ j ∈ range 8, delayed (7-j) X i

theorem moving_eq (X : Grid) : rowMask * tab X = word 71 (moving X) := by
  rw [rev_sum,sum_mul]
  simp_rw [delay_mul (d:=7-_) (Nat.sub_le 7 _)]
  exact word_sums 71 8 (fun j => delayed (7-j) X)

theorem moving_row (X : Grid) {i : ℕ} (hi : i < 8) : moving X (8*i+7) = rowSum X i := by
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [delayed,ite_eq_left (by omega), show (8*i+7-(7-j))/8=i by omega,
    show (8*i+7-(7-j))%8=j by omega]

theorem moving_le {X : Grid} (h : ∀ i j : ℕ, i < 8 → j < 8 → X i j ≤ tiny) (i : ℕ) :
    moving X i < band := by
  have e : moving X i ≤ ∑ _ ∈ range 8, tiny := by
    apply sum_le_sum
    intro j _
    unfold delayed
    split
    · apply h <;> omega
    · exact Nat.zero_le _
  simp at e
  exact lt_of_le_of_lt e (by decide)

theorem column (f : ℕ → ℕ) :
    tab (fun i j => if j = 0 then f i else 0) * rowMask = tab (fun i _ => f i) := by
  rw [tab_sum,tab_sum,mask_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_range,show 0 < 8 by decide,ite_true,
     add_zero,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_add,mul_assoc]

theorem all_rows {X : Grid} (h : ∀ i j : ℕ, i < 8 → j < 8 → X i j ≤ tiny) :
    rowMask * (((rowMask * tab X) >>> 1904) &&& (colMask * mask)) = tab (fun i _ => rowSum X i) := by
  have hb : band < R := by decide
  have hm : ∀ i, i < 71 → moving X i < R := fun i _ => (moving_le h i).trans hb
  let Y : Grid := fun i j => moving X (8*i+j+7)
  have hy : Bounded Y R := fun i j _ _ => (moving_le h _).trans hb
  have e : (rowMask * tab X) >>> 1904 = tab Y := by
    rw [moving_eq,Nat.shiftRight_eq_div_pow,show 2^1904 = R^7 by decide]
    have lt : (word 71 (moving X)) / R^7 < R^64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < R^7),←pow_add]
      exact word_lt hm
    rw [← word_lane lt]
    apply word_congr
    intro i hi
    change (word 71 (moving X) / R^7) / R^i % R = moving X (8*(i/8)+i%8+7)
    rw [Nat.div_div_eq_div_mul,←pow_add,show 8*(i/8)+i%8+7=7+i by omega]
    exact lane_word (by omega) hm
  rw [e,col_mask,tab_and hy (fun i j _ _ => by split <;> decide),mul_comm]
  refine Eq.trans (congrArg (fun x => x * rowMask) ?_) (column (rowSum X))
  apply tab_congr
  intro i j hi hj
  by_cases e : j = 0
  · subst j
    simp only [Y,moving_row X hi,ite_true]
    rw [mask_def,band_def]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow ((row_le h hi).trans_lt (by decide))
  · simp [e]

end Reservations.Exterior.CertKernel.Ultra
