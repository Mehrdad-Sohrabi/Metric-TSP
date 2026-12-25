import Reservations.UltraGrid

/-! ## The packed square-completion update -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset CopoSquare
set_option maxHeartbeats 850000
set_option maxRecDepth 2500
set_option exponentiation.threshold 300

def ratio (d : ℕ) := (band+(d-1))/d
def bump (d x y : ℕ) := (mask+ratio d*(x*y))/band

theorem bump_ge (x y : ℕ) {d : ℕ} (hd : 0 < d) :
    x*y ≤ d * bump d x y := by
  have hb := ceil_mul_ge band d hd
  have ht := ceil_mul_ge (ratio d * (x*y)) band (by decide : 0 < band)
  change band ≤ d * ratio d at hb
  rw [add_comm _ (band-1),←mask_def] at ht
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < band)
  calc
    band * (x*y) ≤ d * ratio d * (x*y) := Nat.mul_le_mul_right _ hb
    _ = d * (ratio d * (x*y)) := Nat.mul_assoc .. 
    _ ≤ d * (band * bump d x y) := Nat.mul_le_mul_left _ ht
    _ = _ := by ring

theorem bump_bound {x y d p : ℕ} (hp : p ≤ tiny) (hd : d ≤ p)
    (hx : x*x ≤ p*d) (hy : y*y ≤ p*d) :
    mask + ratio d * (x*y) < band * (2*p+1) := by
  have hxy : x*y ≤ p*d := by
    rcases le_total x y with le | le
    · exact (Nat.mul_le_mul_right _ le).trans hy
    · exact (Nat.mul_le_mul_left _ le).trans hx
  have hdv : ratio d * d ≤ 2*band := by
    have hm := Nat.div_mul_le_self (band+(d-1)) d
    have : d < band := lt_of_le_of_lt (hd.trans hp) (by decide)
    exact hm.trans (by omega)
  have hmul : ratio d * (x*y) ≤ 2*band*p := by
    apply (Nat.mul_le_mul_left _ hxy).trans
    rw [Nat.mul_comm p d, ←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hdv
  have hm : mask < band := by decide
  calc
    mask + _ < band + 2*band*p := Nat.add_lt_add_of_lt_of_le hm hmul
    _ = _ := by ring

theorem bump_le {x y d p : ℕ} (hp : p ≤ tiny) (hd : d ≤ p)
    (hx : x*x ≤ p*d) (hy : y*y ≤ p*d) : bump d x y ≤ 2*p := by
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < band)).mpr
    (by rw [Nat.mul_comm _ band]; exact bump_bound hp hd hx hy))

theorem advance_eq {L : ℕ → ℕ} {X : Grid} {a b d p : ℕ} (hp : p ≤ tiny)
    (hd : d ≤ p) (h : ∀ i, i < 8 → L i * L i ≤ p*d)
    (he : a*b = tab (fun i j => L i * L j)) :
    advance (tab X) a b d = tab (fun i j => X i j + bump d (L i) (L j)) := by
  change tab X + (F &&& ((F + ratio d * (a*b)) >>> 104)) = _
  have e : F = tab (fun _ _ => mask) := word_mask.symm
  have hm : F + ratio d * (a*b) = tab (fun i j => mask + ratio d * (L i * L j)) := by
    rw [e,he,tab_mul,tab_add]
  rw [hm,tab_clip,tab_add]
  · rfl
  · intro i j hi hj
    exact lt_of_lt_of_le (bump_bound hp hd (h _ hi) (h _ hj)) (Nat.mul_le_mul_left _
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) 1) (by decide)))
end Reservations.Exterior.CertKernel.Ultra
