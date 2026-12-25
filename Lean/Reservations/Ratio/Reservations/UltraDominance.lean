import Reservations.UltraRows

/-! ## Correctness of the diagonal dominance test -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare
set_option maxHeartbeats 460000
set_option maxRecDepth 1300
set_option exponentiation.threshold 300

def tag (x p : ℕ) := if p ≤ x then 1 else 0

theorem guard_bit_aux (k : ℕ) {x p : ℕ} (hx : x < (2^k)) (hp : p < (2^k)) :
    (((2^k) + x - p) &&& (2^k)) = (2^k) * tag x p := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  unfold tag
  by_cases e : i = k
  · subst i
    simp only [decide_true, Bool.and_true]
    split
    · rw [mul_one, Nat.testBit_two_pow_self]
      apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      · omega
      · rw [pow_succ]
        omega
    · rw [mul_zero,Nat.zero_testBit]
      apply Nat.testBit_lt_two_pow
      omega
  · rw [decide_eq_false (Ne.symm e),Bool.and_false]
    split <;> simp only [mul_one,mul_zero,Nat.zero_testBit,Nat.testBit_two_pow,decide_eq_false (Ne.symm e)]

theorem guard_mask_aux (k : ℕ) {x p : ℕ} (hx : x < (2^k)) :
    (((2^k)+x-p) &&& ((2^k - 1) * tag x p)) = x-p := by
  unfold tag
  split
  · rename_i h
    rw [mul_one,Nat.and_two_pow_sub_one_eq_mod,
      Nat.add_sub_assoc h,Nat.add_mod_left,Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Nat.sub_le ..) hx
  · simp;omega

theorem guard_bit {x p : ℕ} (hx : x < band) (hp : p < band) :
    ((band + x - p) &&& band) = band * tag x p := guard_bit_aux 104 hx hp

theorem guard_mask {x p : ℕ} (hx : x < band) :
    ((band+x-p) &&& (mask * tag x p)) = x-p := guard_mask_aux 104 hx

def Small (X : Grid) := ∀ i j : ℕ, i < 8 → j < 8 → X i j ≤ tiny
def Sym (X : Grid) := ∀ i j : ℕ, i < 8 → j < 8 → X i j = X j i
def neg (X : Grid) (p : ℕ) : Grid := fun i j => X i j-p

theorem decode (H allL mask colMask rowMask diagH : ℕ) (p n d t k b : ℕ)
    (hd : H+n-p*allL = d)
    (ht : ((d &&& H) >>> 104) = t)
    (hk : (d &&& (t*mask)) = k)
    (hb : rowMask * (((rowMask*k) >>> 1904) &&& (colMask*mask)) = b)
    (pass : ddAux H allL mask colMask rowMask diagH p n = true) :
    t = 0 ∨ (((H + p*allL) - (n + b)) &&& diagH) = diagH := by
  change (match Nat.beq (((H + n - p*allL) &&& H) >>> 104) 0 with
    | true => true
    | false =>
      let k := (H + n - p*allL) &&& ((((H + n - p*allL) &&& H) >>> 104) * mask)
      let sums := ((rowMask*k) >>> 1904) &&& (colMask * mask)
      Nat.beq (((H + p*allL) - (n + rowMask * sums)) &&& diagH) diagH) = true at pass
  rw [hd,ht,hk] at pass
  split at pass
  · rename_i he
    exact Or.inl (Nat.beq_eq.mp he)
  · rw [←hb]
    exact Or.inr (Nat.beq_eq.mp pass)

theorem diag_test {X : Grid} {p : ℕ} (h : Small X) (hp : p ≤ tiny)
    (pass : dd p (tab X) = true) :
    ∀ i : ℕ, i < 8 → X i i + rowSum (neg X p) i ≤ p := by
  have hT : 20*tiny < band := by decide
  have hR : 3*band < R := by decide
  have hpb : p < band := by omega
  have hpR : band + p < R := by omega
  have hjk (x y : ℕ) (hx : x ≤ tiny) (hy : y ≤ 8*tiny) : x+y ≤ band+p := by omega
  have hfinal (x y : ℕ) (he : band ≤ band+p-(x+y)) : x+y ≤ p := by omega
  let A : Grid := fun i j => band + X i j - p
  let T : Grid := fun i j => tag (X i j) p
  let N := neg X p
  have hN : Small N := fun i j hi hj => (Nat.sub_le ..).trans (h i j hi hj)
  have hA : Bounded A R := by
    intro i j hi hj
    dsimp [A]
    have := h i j hi hj
    omega
  have def_eq : H + tab X - p*allL = tab A := by
    rw [←tab_band,tab_add,tab_const]
    exact tab_sub (X:=fun i j => band+X i j) (Y:=fun _ _ => p) (fun _ _ _ _ => by omega)
  have tag_eq : (tab A &&& H) >>> 104 = tab T := by
    rw [←tab_band,tab_and hA (fun _ _ _ _ => by decide)]
    have aux : tab (fun i j => A i j &&& band) = band * tab T := by
      rw [tab_mul]
      exact tab_congr fun i j hi hj =>
        guard_bit (lt_of_le_of_lt (h _ _ hi hj) (by decide)) hpb
    rw [aux,Nat.shiftRight_eq_div_pow,←band_def,
      Nat.mul_div_cancel_left _ (by decide : 0 < band)]
  have neg_eq : (tab A &&& (tab T * mask)) = tab N := by
    rw [mul_comm,tab_mul,tab_and hA]
    · exact tab_congr fun i j hi hj => guard_mask (lt_of_le_of_lt (h _ _ hi hj) (by decide))
    · intro i j _ _
      dsimp only [T,tag]
      split <;> decide
  let D : Grid := fun i j => if i = j then band else 0
  have hD : Bounded D R := by intro i j _ _;unfold D;split <;> decide
  rcases decode H allL mask colMask rowMask diagH p _ _ _ _ _ def_eq tag_eq neg_eq (all_rows hN) pass with et|eq
  · have le (i j) (hi : i < 8) (hj : j < 8) : X i j ≤ p := by
      have te := lane_tab (X:=T) (by intro a b _ _;unfold T tag; split <;> decide) hi hj
      rw [et] at te
      simp [lane,T,tag] at te
      exact te.le
    intro i hi
    have es : rowSum (neg X p) i = 0 :=
      sum_eq_zero fun j hj => Nat.sub_eq_zero_of_le (le i j hi (mem_range.mp hj))
    rw [es,add_zero]
    exact le _ _ hi hi
  · let L : Grid := fun i j => band+p-(X i j + rowSum N i)
    have hL : Bounded L R := by intro i j _ _; exact (Nat.sub_le ..).trans_lt hpR
    have ev : H + p*allL - (tab X + tab (fun i _ => rowSum N i)) = tab L := by
      rw [←tab_band,tab_const,tab_add,tab_add]
      apply tab_sub
      intro i j hi hj
      exact hjk _ _ (h i j hi hj) (row_le hN hi)
    rw [ev,diagonal,tab_and hL hD] at eq
    intro i hi
    have h' := lane_tab (X:=fun i j => L i j &&& D i j)
      (fun _ _ a b => Nat.and_le_left.trans_lt (hL _ _ a b)) hi hi
    rw [eq,lane_tab hD hi hi] at h'
    change D i i = (L i i &&& D i i) at h'
    have hd : D i i = band := ite_eq_left rfl
    rw [hd] at h'
    have hle := h'.trans_le Nat.and_le_left
    exact hfinal _ _ hle

end Reservations.Exterior.CertKernel.Ultra
