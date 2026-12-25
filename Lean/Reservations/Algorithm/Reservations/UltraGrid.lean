import Reservations.UltraWord

/-! ## Matrix packing with one digit for each ordered pair -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 20000
abbrev Grid := ℕ → ℕ → ℕ
def tab (X : Grid) := word 64 (fun i => X (i/8) (i%8))
def Bounded (X : Grid) (m : ℕ) := ∀ i j : ℕ, i < 8 → j < 8 → X i j < m

theorem tab_add (X Y : Grid) : tab X + tab Y = tab (fun i j => X i j + Y i j) := word_add _ _ _
theorem tab_mul (X : Grid) (a : ℕ) : a * tab X = tab (fun i j => a * X i j) := word_mul _ _ _
theorem tab_sub {X Y : Grid} (h : ∀ i j : ℕ, i < 8 → j < 8 → Y i j ≤ X i j) :
    tab X - tab Y = tab (fun i j => X i j - Y i j) :=
  word_sub (f:=fun i => X (i/8) (i%8)) (g:=fun i => Y (i/8) (i%8))
    (fun i hi => h _ _ (by omega) (by omega))
theorem tab_congr {X Y : Grid} (h : ∀ i j : ℕ, i < 8 → j < 8 → X i j = Y i j) :
    tab X = tab Y := word_congr (f:=fun i => X (i/8) (i%8)) (g:=fun i => Y (i/8) (i%8))
    (fun i hi => h _ _ (by omega) (by omega))
theorem tab_and {X Y : Grid} (hx : Bounded X R) (hy : Bounded Y R) :
    tab X &&& tab Y = tab (fun i j => X i j &&& Y i j) :=
  word_and (f:=fun i => X (i/8) (i%8)) (g:=fun i => Y (i/8) (i%8))
    (fun i hi => hx _ _ (by omega) (by omega)) (fun i hi => hy _ _ (by omega) (by omega))
theorem tab_clip {X : Grid} (hx : Bounded X (band*band)) :
    F &&& (tab X >>> 104) = tab (fun i j => X i j / band) := by
  rw [← word_mask]
  exact word_clip (f:=fun i => X (i/8) (i%8)) (fun i hi => hx _ _ (by omega) (by omega))
theorem tab_zero : tab (fun _ _ => 0) = 0 := word_zero _
theorem tab_band : tab (fun _ _ => band) = H := word_high
theorem tab_one : tab (fun _ _ => 1) = allL := word_one
theorem tab_const (p : ℕ) : p * allL = tab (fun _ _ => p) := by
  rw [←tab_one,tab_mul];simp only [mul_one]

theorem tab_lt {X : Grid} (h : Bounded X R) : tab X < R^64 :=
  word_lt (f:=fun i => X (i/8) (i%8)) (fun i hi => h _ _ (by omega) (by omega))

theorem lane_tab {X : Grid} (h : Bounded X R) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    lane (8*i+j) (tab X) = X i j := by
  unfold tab
  rw [lane_word (by omega) (fun k hk => h _ _ (by omega) (by omega)),
      show (8*i+j)/8 = i by omega,show (8*i+j)%8 = j by omega]

theorem extract_tab {X : Grid} (h : Bounded X band) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    extract (tab X) (272*(8*i+j)) = X i j := by
  change ((tab X >>> (272*(8*i+j))) &&& mask) = _
  rw [Nat.shiftRight_eq_div_pow,mask_def,band_def,Nat.and_two_pow_sub_one_eq_mod,pow_mul,
    ← show R = 2^272 from rfl,←band_def]
  have e := lane_tab (X:=X) (fun i j a b => lt_trans (h i j a b) (by decide : band < R)) hi hj
  unfold lane at e
  rw [←Nat.mod_mod_of_dvd _ (by exact pow_dvd_pow 2 (by decide : 104 ≤ 272) : band ∣ R),
    e,Nat.mod_eq_of_lt (h i j hi hj)]

theorem tab_sum (X : Grid) :
    tab X = ∑ i ∈ range 8, ∑ j ∈ range 8, X i j * R^(8*i+j) := by
  unfold tab
  rw [word_sum, ← sum_product']
  symm
  apply sum_bij (fun x _ => 8*x.1 + x.2)
  · simp only [mem_product,mem_range]; rintro ⟨i,j⟩ ⟨hi,hj⟩;dsimp at *;omega
  · rintro ⟨i,j⟩ h ⟨k,l⟩ h' he
    simp only [mem_product,mem_range,Prod.mk.injEq] at *
    omega
  · intro n hn
    simp only [mem_product,mem_range] at *
    exact ⟨(n/8,n%8),⟨by dsimp;omega,by dsimp;omega⟩,by dsimp;omega⟩
  · rintro ⟨i,j⟩ h
    change X i j * R^(8*i+j) = X ((8*i+j)/8) ((8*i+j)%8) * R^(8*i+j)
    simp only [mem_product,mem_range] at h
    rw [show (8*i+j)/8=i by omega, show (8*i+j)%8=j by omega]

theorem tab_outer (f g : ℕ → ℕ) :
    (∑ j ∈ range 8, g j * R^j) * (∑ i ∈ range 8, f i * R^(8*i)) =
    tab (fun i j => f i * g j) := by
  rw [tab_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  rw [pow_add]
  ring

end Reservations.Exterior.CertKernel.Ultra
