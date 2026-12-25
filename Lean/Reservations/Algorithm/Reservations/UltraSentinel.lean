import Reservations.UltraRaw
import Reservations.UltraPairDef
/-! ## Simultaneous division of every lane, including a sentinel -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset
set_option maxHeartbeats 1100000
set_option maxRecDepth 2300
set_option exponentiation.threshold 300

def seq65 (X : Grid) (q : ℕ) (i : ℕ) := if i < 64 then X (i/8) (i%8) else q

theorem aug_word (X : Grid) (q : ℕ) :
    aug X q = word 65 (seq65 X q) := by
  unfold aug tab
  rw [word_sum, word_sum, sum_range_succ _ 64,top_eq]
  refine congrArg₂ (fun a b : ℕ => a+b) ?_ ?_
  · apply sum_congr rfl
    intro i hi
    rw [seq65,ite_eq_left (mem_range.mp hi)]
  · rw [seq65,ite_eq_right (by decide)]

theorem aug_add (X Y : Grid) (a b : ℕ) :
    aug X a + aug Y b = aug (fun i j => X i j + Y i j) (a+b) := by
  rw [aug,aug,aug,Nat.add_add_add_comm,tab_add,Nat.add_mul]

theorem aug_mul (X : Grid) (a b : ℕ) :
    a * aug X b = aug (fun i j => a * X i j) (a*b) := by
  rw [aug,aug,Nat.mul_add,tab_mul,Nat.mul_assoc]

theorem aug_sub {X Y : Grid} (b : ℕ) (h : ∀ i j, i < 8 → j < 8 → Y i j ≤ X i j) :
    aug X b - tab Y = aug (fun i j => X i j - Y i j) b := by
  have le : tab Y ≤ tab X := by
    rw [tab_sum,tab_sum]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
      Nat.mul_le_mul_right _ (h _ _ (mem_range.mp hi) (mem_range.mp hj))
  rw [aug,aug,Nat.add_comm, Nat.add_sub_assoc le,Nat.add_comm, tab_sub h]

theorem aug_const (a b : ℕ) : a*allL+b*top = aug (fun _ _ => a) b := by
  rw [tab_const];rfl

theorem mask65 : bnd*mask = word 65 (fun _ => mask) := by decide +kernel

def multiplier : ℕ := 202824096036516704239473
def ceilingBound : ℕ := 1000000000000000000

theorem dyadic_exact {x : ℕ} (hx : x ≤ ceilingBound) :
    multiplier*x/band = x/100000000 := by
  rw [show multiplier = 202824096036516704239473 from rfl,
      show band = 20282409603651670423947251286016 from rfl]
  unfold ceilingBound at hx
  omega

theorem maskRound {X : Grid} {q : ℕ} (h : ∀ i j, i < 8 → j < 8 → X i j ≤ q)
    (hq : q ≤ ceilingBound) :
    ((bnd*mask) &&& ((aug X q * multiplier) >>> 104)) =
      aug (fun i j => X i j / 100000000) (q / 100000000) := by
  have hm : ∀ i, i < 65 → seq65 X q i ≤ ceilingBound := by
    intro i _
    unfold seq65
    split
    · exact (h _ _ (by omega) (by omega)).trans hq
    · exact hq
  rw [mask65,aug_word,aug_word,Nat.mul_comm _ multiplier,word_mul,word_clip]
  · apply word_congr
    intro i hi
    rw [dyadic_exact (hm i hi)]
    unfold seq65
    split <;> rfl
  · intro i hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hm i hi)) (by decide)

end Reservations.Exterior.CertKernel.Ultra
