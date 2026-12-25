import Reservations.PaperFewTests

/-!
# The conditioned witness union in §13

With two independent designations, its mask-conditional cost is
3/8 times the sum of the active indicators plus 1/8 times their XOR.
The extra inhomogeneous equation gives the 7/16 conditional bound
whenever the XOR is not forced by that equation and the owner's bit.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1550000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem conditioned_xor (hh : D.Distinct) (g : D.Regular)
    {i k : J} (ne : i ≠ k) {z : A} (lo : D.Below D.n z)
    (nk : z ≠ D.mark k) (ns : z ≠ D.mark i + D.mark k) :
    D.E 0 (fun x => (1 - miss (D.mark k) x) * (miss (D.mark i) x *
      (1 - miss z x))) ≤ 1/8 := by
  by_cases h : z = 0
  · subst z
    simp [miss,ind,D.E_const]
  by_cases hi : z = D.mark i
  · subst z
    have hz (x : Mask A) : (1 - miss (D.mark k) x) * (miss (D.mark i) x *
        (1 - miss (D.mark i) x)) = 0 := by
      by_cases h : x (D.mark i) = 0 <;> simp [miss,ind,h]
    rw [funext hz,D.E_const]
    norm_num
  have eq (x) : (1 - miss (D.mark k) x) * (miss (D.mark i) x * (1 - miss z x)) =
      miss (D.mark i) x - miss (D.mark i) x * miss (D.mark k) x -
      miss z x * miss (D.mark i) x + miss z x * miss (D.mark i) x * miss (D.mark k) x := by ring
  have nf : D.mark k ≠ z + D.mark i := by
    intro e
    exact ns (by rw [e,add_comm z,←add_assoc,double_zero,zero_add])
  rw [funext eq,D.E_add,D.E_sub,D.E_sub,D.miss_mean,D.fair_mark hh g.complete,
    D.fair_two hh g.complete ne,D.fair_pairP g.complete lo (D.mark_below i) h (hh.nz i) hi,
    D.fair_three_row hh g.complete lo h hi nk ne nf]
  norm_num

theorem conditioned_mark (hh : D.Distinct) (g : D.Regular)
    {i m : J} (ne : i ≠ m) (k : J) :
    D.E 0 (fun x => (1 - miss (D.mark k) x) * (miss (D.mark i) x * miss (D.mark m) x)) ≤ 1/8 := by
  have h := D.E_halving_two g.complete (D.mark_below i) (D.mark_below m) (D.mark_below k)
  rw [D.fair_two hh g.complete ne] at h
  have e (x) : (1 - miss (D.mark k) x) * (miss (D.mark i) x * miss (D.mark m) x) =
      miss (D.mark i) x * miss (D.mark m) x -
      miss (D.mark i) x * miss (D.mark m) x * miss (D.mark k) x := by ring
  rw [funext e,D.E_sub,D.fair_two hh g.complete ne]
  linarith only [h]

variable [Fintype J]

theorem design_xor {m a : J} (ne : m ≠ a) (u v : Bool) (x : Mask A) :
    ∑ s, ind (D.designPair m a u v x s) =
      samples J * (3/8 * (miss (D.mark m) x + miss (D.mark a) x) +
        1/8 * (1 - miss (D.mark m + D.mark a) x)) := by
  have h := D.specW_sum x u v ne
  have e (s : J → Bool) : ind (D.SpecW x s m a u v) =
      ind (D.designPair m a u v x s) +
      miss (D.mark m) x * miss (D.mark a) x * (ind (s m = !u) * ind (s a = !v)) := by
    by_cases hm : x (D.mark m) = 0 <;> by_cases ha : x (D.mark a) = 0 <;>
      simp only [SpecW,designPair,miss,ind,hm,ha,↓reduceIte,false_and,true_and,false_or,and_false,
        or_false,zero_mul,mul_zero,one_mul,add_zero]
    cases u <;> cases v <;> cases s m <;> cases s a <;> norm_num
  rw [sum_congr rfl (fun s _ => e s),sum_add_distrib,← mul_sum,coin_quarterP ne] at h
  have xor (x : Mask A) : 1 - miss (D.mark m + D.mark a) x =
      miss (D.mark m) x + miss (D.mark a) x - 2 * miss (D.mark m) x * miss (D.mark a) x := by
    simp only [miss_char,char_add]
    ring
  rw [xor]
  linarith only [h]

theorem design_improved (hh : D.Distinct) (g : D.Regular)
    {i k m a : J} (u v : Bool) (ma : m ≠ a) (im : i ≠ m) (ia : i ≠ a) (ik : i ≠ k)
    (nk : D.mark m + D.mark a ≠ D.mark k)
    (ns : D.mark m + D.mark a ≠ D.mark i + D.mark k) :
    D.E 0 (fun x => (1 - miss (D.mark k) x) * (miss (D.mark i) x *
      ∑ s, ind (D.designPair m a u v x s))) ≤ 7 * samples J / 64 := by
  have h1 := D.conditioned_mark hh g im k
  have h2 := D.conditioned_mark hh g ia k
  have h3 := D.conditioned_xor hh g ik (D.below_add (D.mark_below m) (D.mark_below a)) nk ns
  have eq (x) : (1 - miss (D.mark k) x) * (miss (D.mark i) x *
      ∑ s, ind (D.designPair m a u v x s)) =
    samples J * (3/8 * ((1 - miss (D.mark k) x) * (miss (D.mark i) x * miss (D.mark m) x)) +
      3/8 * ((1 - miss (D.mark k) x) * (miss (D.mark i) x * miss (D.mark a) x)) +
      1/8 * ((1 - miss (D.mark k) x) * (miss (D.mark i) x * (1 - miss (D.mark m + D.mark a) x)))) := by
    rw [D.design_xor ma]
    ring
  rw [funext eq,D.E_mul,D.E_add,D.E_add,D.E_mul,D.E_mul,D.E_mul]
  have hs := samples_pos (J := J)
  linarith only [mul_le_mul_of_nonneg_left h1 hs.le,mul_le_mul_of_nonneg_left h2 hs.le,
    mul_le_mul_of_nonneg_left h3 hs.le]

end Reservations.Selection.System
