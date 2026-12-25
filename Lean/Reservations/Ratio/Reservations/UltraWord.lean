import Reservations.UltraBase

/-! ## Arithmetic on a sequence of 272-bit words -/

namespace Reservations.Exterior.CertKernel.Ultra
open Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option exponentiation.threshold 20000

def R : ℕ := 2^272
theorem r_pos : 0 < R := by decide
theorem band_def : band = 2^104 := rfl
theorem mask_def : mask = band-1 := rfl

def word : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0 + R * word n (fun i => f (i+1))

def lane (i x : ℕ) := x / R^i % R

theorem word_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i < n → f i = g i) :
    word n f = word n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [word,h 0 (by omega),ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i hi => h _ (by omega))]

theorem word_add (n : ℕ) (f g : ℕ → ℕ) :
    word n f + word n g = word n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [word, ← ih]
    ring

theorem word_mul (n a : ℕ) (f : ℕ → ℕ) :
    a * word n f = word n (fun i => a * f i) := by
  induction n generalizing f with
  | zero => simp [word]
  | succ n ih =>
    simp only [word, ← ih]
    ring

theorem word_zero (n : ℕ) : word n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word,ih]

theorem word_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i < n → g i ≤ f i) :
    word n f - word n g = word n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [word_add]
  exact word_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm

theorem word_sum (n : ℕ) (f : ℕ → ℕ) : word n f = ∑ i ∈ range n, f i * R^i := by
  induction n generalizing f with
  | zero => simp [word]
  | succ n ih =>
    rw [word,ih,sum_range_succ',mul_sum,add_comm]
    simp only [pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem word_split {n : ℕ} {f : ℕ → ℕ} (h : f 0 < R) :
    word (n+1) f % R = f 0 ∧ word (n+1) f / R = word n (fun i => f (i+1)) := by
  rw [word,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ r_pos,
    Nat.div_eq_of_lt h,zero_add]
  exact ⟨rfl,rfl⟩

theorem word_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i, i < n → f i < R) :
    word n f < R^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [pow_succ,← Nat.div_lt_iff_lt_mul r_pos,(word_split (h 0 (by omega))).2]
    exact ih (f:=fun i => f (i+1)) (fun i hi => h _ (by omega))

theorem lane_word {n i : ℕ} {f : ℕ → ℕ} (hi : i < n) (h : ∀ j, j < n → f j < R) :
    lane i (word n f) = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := word_split (n:=n) (h 0 (by omega))
    cases i with
    | zero => simpa [lane] using h₀
    | succ i =>
      rw [lane,pow_succ',← Nat.div_div_eq_div_mul,h₁]
      exact ih (f:=fun j => f (j+1)) (by omega) (fun j hj => h _ (by omega))

theorem word_and {n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j, j < n → f j < R) (hg : ∀ j, j < n → g j < R) :
    word n f &&& word n g = word n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [word]
  | succ n ih =>
    have h := ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))
    obtain ⟨a,b⟩ := word_split (n:=n) (hf 0 (by omega))
    obtain ⟨c,d⟩ := word_split (n:=n) (hg 0 (by omega))
    conv => lhs; rw [← Nat.mod_add_div (word (n+1) f &&& word (n+1) g) R]
    rw [show (word (n+1) f &&& word (n+1) g) % R = _ from Nat.and_mod_two_pow,
        show (word (n+1) f &&& word (n+1) g) / R = _ from Nat.and_div_two_pow]
    change ((word (n+1) f % R) &&& (word (n+1) g % R)) + R *
      (word (n+1) f / R &&& (word (n+1) g / R)) = _
    rw [a,b,c,d,h,word]

theorem word_lane {n x : ℕ} (h : x < R^n) : word n (fun i => lane i x) = x := by
  induction n generalizing x with
  | zero => simp only [pow_zero] at h; exact (Nat.eq_zero_of_le_zero (by omega : x ≤ 0)).symm
  | succ n ih =>
    rw [word]
    have he (i : ℕ) : lane (i+1) x = lane i (x/R) := by
      rw [lane,lane,pow_succ',Nat.div_div_eq_div_mul]
    rw [show (fun i => lane (i+1) x) = _ from funext he, ih
      ((Nat.div_lt_iff_lt_mul r_pos).mpr (by rw [← pow_succ];exact h))]
    simp only [lane,pow_zero,Nat.div_one]
    exact Nat.mod_add_div _ _

theorem word_clip {n : ℕ} {f : ℕ → ℕ} (h : ∀ i, i < n → f i < band*band) :
    word n (fun _ => mask) &&& (word n f >>> 104) = word n (fun i => f i / band) := by
  let X := word n f
  have hr : R = band * (2^168) := by decide
  have hf (i) (hi : i < n) : f i < R := lt_of_lt_of_le (h i hi) (by decide)
  have hX : X / band < R^n := lt_of_le_of_lt (Nat.div_le_self X band) (word_lt hf)
  rw [Nat.shiftRight_eq_div_pow,← band_def,← word_lane hX]
  rw [word_and (n:=n) (f:=fun _ => mask) (g:=fun i => lane i (X/band)) (fun _ _ => by decide) (fun _ _ => Nat.mod_lt _ r_pos)]
  apply word_congr
  intro i hi
  have e : (X / R^i) % R = f i := lane_word hi hf
  rw [lane,Nat.div_div_eq_div_mul,mul_comm band,← Nat.div_div_eq_div_mul,
    Nat.and_comm,mask_def,band_def,Nat.and_two_pow_sub_one_eq_mod,← band_def,
    Nat.mod_mod_of_dvd _ (by rw [hr]; exact dvd_mul_right _ _)]
  have hd : (X / R ^ i) / band % 2^168 = f i / band := by
    rw [← Nat.mod_mul_right_div_self, ← hr, e]
  rw [← Nat.mod_mod_of_dvd _ (by exact pow_dvd_pow 2 (by decide : 104 ≤ 168) : band ∣ 2^168),hd,
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < band)).mpr (h i hi))]

theorem word_one : word 64 (fun _ => 1) = allL := by decide +kernel
theorem word_high : word 64 (fun _ => band) = H := by decide +kernel
theorem word_mask : word 64 (fun _ => mask) = F := by decide +kernel

end Reservations.Exterior.CertKernel.Ultra
