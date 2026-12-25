import CloudSideTimePrice

/-!
# Polynomial-time exact sums of the incoming shares

The same common denominator as in LP coefficient construction works for
signed sums. The list may be empty, in which case the denominator is 1.
-/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 550000

theorem sum_identity (xs : List ℚ) :
    xs.sum = ((integerize xs).sum : ℚ) / (denominator xs : ℚ) := by
  have aux (L : List ℚ) (hs : ∀ q ∈ L, q ∈ xs) :
      ((L.map (clear (denominator xs))).sum : ℝ) = (denominator xs : ℝ) * (L.sum : ℝ) := by
    induction L with
    | nil => simp
    | cons q L ih =>
      have hq := clear_value (hs q (List.mem_cons_self ..))
      have hL := ih fun a ha => hs _ (List.mem_cons_of_mem _ ha)
      rw [List.map_cons,List.sum_cons,List.sum_cons,Int.cast_add,Rat.cast_add,hq,hL,mul_add]
  apply (Rat.cast_injective : Function.Injective (fun q : ℚ => (q:ℝ)))
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,eq_div_iff,integerize,
    aux xs (fun _ h => h),mul_comm]
  exact Nat.cast_ne_zero.mpr (denominator_pos xs).ne'

theorem rationalSum_poly :
    ComputableInPolyTime List.sum (encList encRat) encRat := by
  have hn := rat_intCast.comp (intBin_sum.comp integerize_poly)
  have hd := rat_natCast.comp denominator_poly
  exact (rat_div' hn hd).of_enc_eq fun xs => congrArg encRat (sum_identity xs)

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.rationalSum_poly
