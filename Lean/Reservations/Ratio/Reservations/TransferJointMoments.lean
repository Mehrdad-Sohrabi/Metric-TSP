import Reservations.TransferJointGeometry

/-!
# Walsh coefficients under the two zero-mark equations

Every conditional character has nonnegative mean. For rows below
the common top the only characters with nonzero mean are the zero
row and the paired slot itself. The estimates below isolate this
fact from the finite panel computation.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Joint
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1350000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j} {a : A}

def slice (q : D.SinglePair j) (f : Mask A → ℝ) :=
  D.E 0 (fun x => miss (D.mark q.k) x * miss (D.mark q.i) x * f x)

variable (reg : D.Regular) (hh : D.Distinct)

theorem slice_add (q : D.SinglePair j) (f g : Mask A → ℝ) :
    slice q (fun x => f x + g x) = slice q f + slice q g := by
  simp only [slice,mul_add,D.E_add]

theorem slice_sub (q : D.SinglePair j) (f g : Mask A → ℝ) :
    slice q (fun x => f x - g x) = slice q f - slice q g := by
  simp only [slice,mul_sub,D.E_sub]

theorem slice_mul (q : D.SinglePair j) (t : ℝ) (f : Mask A → ℝ) :
    slice q (fun x => t * f x) = t * slice q f := by
  simp only [slice,mul_left_comm (_*_) t,D.E_mul]

include reg hh in
theorem slice_const (q : D.SinglePair j) (t : ℝ) :
    slice q (fun _ => t) = t/4 := by
  rw [slice,D.E_mul',D.fair_two hh reg.complete (show q.k ≠ q.i from
    fun e => q.earlier.ne (congrArg D.ht e.symm))]
  ring

theorem sliced (q : D.SinglePair j) (a : A) : slice q (char a) =
    (D.coeff 0 a + D.coeff 0 (D.mark q.k + a) + D.coeff 0 (D.mark q.i + a) +
     D.coeff 0 (D.mark q.k + D.mark q.i + a)) / 4 := by
  have e (x : Mask A) : miss (D.mark q.k) x * miss (D.mark q.i) x * char a x =
      (char a x + char (D.mark q.k + a) x + char (D.mark q.i + a) x +
       char (D.mark q.k + D.mark q.i + a) x) / 4 := by
    simp only [miss_char,char_add]
    ring
  simp only [slice,e,D.E_div,D.E_add,coeff]

include reg in
theorem positive_coeff (bound : D.Below D.n a) : 0 ≤ D.coeff 0 a := by
  by_cases zero : a = 0
  · subst a
    simp only [D.coeff_zero,zero_le_one]
  exact (D.fair_nonzero reg.complete bound zero).ge

namespace Frame
variable (g : Frame q)

theorem lowC : D.Below (D.ht g.p.k) g.c :=
  fun _ h => (D.top _ _).1 _ (g.p.earlier.trans_le h)
theorem lowZ : D.Below (D.ht g.p.k) g.z :=
  fun _ h => (D.top _ _).1 _ (g.rz.trans_le h)
theorem lowH : D.Below (D.ht g.p.k) g.H :=
  fun _ h => D.mark_lower _ _ (g.p.earlier.le.trans h)
theorem lowK : D.Below (D.ht g.p.k) g.K :=
  fun _ h => D.mark_lower _ _ (g.rz.le.trans h)
theorem lowT : D.Below (D.ht g.p.k) g.T :=
  fun _ h => D.mark_lower _ _ (g.short.le.trans h)
theorem lowV : D.Below (D.ht g.p.k) g.v :=
  fun _ h => (D.top _ _).1 _ (g.short.trans_le h)

include reg
theorem pos (bound : D.Below (D.ht g.p.k) a) : 0 ≤ slice q (char a) := by
  have ha : D.Below D.n a := fun n h => bound _ ((D.bound _).le.trans h)
  rw [sliced]
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (positive_coeff reg ha)
    (positive_coeff reg (D.below_add (D.mark_below _) ha)))
    (positive_coeff reg (D.below_add (D.mark_below _) ha)))
    (positive_coeff reg (D.below_add (D.below_add (D.mark_below _) (D.mark_below _)) ha)))
    (by norm_num)

theorem vanishes (bound : D.Below (D.ht g.p.k) a) (zero : a ≠ 0) (slot : a ≠ g.v) :
    slice q (char a) = 0 := by
  have ha : D.Below D.n a := fun n h => bound _ ((D.bound _).le.trans h)
  have b := D.value_below g.M g.d
  have ne : g.v + a ≠ 0 := fun h => slot (add_right_cancel (h.trans (double_zero _).symm)).symm
  rw [sliced,D.fair_nonzero reg.complete ha zero,
    D.fair_coeff (top_add_below g.left bound) (D.bound _),
    D.fair_coeff (top_add_below g.right bound) (D.bound _),
    g.eq,D.fair_nonzero reg.complete (D.below_add b ha) ne]
  norm_num

end Frame
end Reservations.Selection.System.Transfer.Joint
#print axioms Reservations.Selection.System.Transfer.Joint.Frame.vanishes
