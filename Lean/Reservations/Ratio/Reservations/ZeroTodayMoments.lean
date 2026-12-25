import Reservations.PaperSourceMixed
import Reservations.TransferMassThree

/-!
# §13, a sharp singleton estimate in the complementary case

Restricting a fair mask to homogeneous zeros gives nonnegative Walsh
coefficients. If the sum of two test rows has zero coefficient on that
restriction, the probability that both bits are nonzero is at most 1/4.
The test below keeps the owner's bit in the restriction throughout.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- No independence between the two rows is assumed. -/
theorem both_positive_le_quarter (reg : D.Regular) {a d v m r t : A}
    (ha : D.Below D.n a) (hd : D.Below D.n d)
    (hv : D.Below D.n v) (hm : D.Below D.n m)
    (hr : D.Below D.n r) (ht : D.Below D.n t)
    (hz : D.E 0 (fun x => char (r+t) x * (miss m x * (miss v x * (miss a x * miss d x)))) = 0) :
    D.E 0 (fun x => miss v x * miss a x * miss d x * miss m x *
      ind (x r ≠ 0 ∧ x t ≠ 0)) ≤
      D.E 0 (fun x => miss v x * miss a x * miss d x * miss m x) / 4 := by
  let f := fun x : Mask A => miss v x * miss a x * miss d x * miss m x
  have nn (w : A) (hw : D.Below D.n w) : 0 ≤ D.E 0 (fun x => char w x * f x) := by
    have h := D.E_char_prod_nonneg reg.complete (univ : Finset (Fin 4)) ![v,a,d,m]
      (fun i _ => by fin_cases i <;> simpa) w hw
    simpa [Fin.prod_univ_succ,f,mul_assoc] using h
  have mask (w : A) (x : Mask A) : ind (x w ≠ 0) = (1 - char w x)/2 := by
    rcases binary (x w) with e|e <;> norm_num [ind,char,e]
  have eq (x : Mask A) : f x * ind (x r ≠ 0 ∧ x t ≠ 0) =
      (f x - char r x * f x - char t x * f x +
      char (r+t) x * (miss m x * (miss v x * (miss a x * miss d x)))) / 4 := by
    rw [ind_and,mask,mask,char_add]
    unfold f
    ring
  change D.E 0 (fun x => f x * ind (x r ≠ 0 ∧ x t ≠ 0)) ≤ D.E 0 f / 4
  rw [funext eq,D.E_div,D.E_add,D.E_sub,D.E_sub,hz]
  linarith only [nn r hr,nn t ht]

theorem high_row_off {v a d : A} {k : ℕ}
    (h : D.Top k v) (ha : D.Below k a) (hd : D.Below k d) : outside_two v a d := by
  have ne {z : A} (t : D.Top k z) : z ≠ 0 :=
    fun e => one_ne_zero (t.2.symm.trans (by rw [e,map_zero]))
  exact ⟨ne h,ne (top_add_below h ha),ne (top_add_below h hd),
    ne (top_add_below (top_add_below h ha) hd)⟩

/-- A fresh owner bit and a singleton plane. Only two off-plane tests
remain after eliminating the owner bit. -/
theorem twice_off_zero (reg : D.Regular) {a d v m w : A} {k : ℕ}
    (ha : D.Below k a) (hd : D.Below k d)
    (hv : D.Top k v) (hk : k < D.n) (hm : D.Below k m) (hw : D.Below k w)
    (h : outside_two w a d) (h' : outside_two (w+m) a d) :
    D.E 0 (fun x => char w x * (miss m x * (miss v x * (miss a x * miss d x)))) = 0 := by
  have lo {z : A} (p : D.Below k z) : D.Below D.n z := fun i hi => p i (hk.le.trans hi)
  have kill {z : A} (p : D.Below k z) (u : outside_two z a d) :
      D.E 0 (fun x => char z x * (miss v x * (miss a x * miss d x))) = 0 := by
    have top : D.Top k (z+v) := by rw [add_comm]; exact top_add_below hv p
    exact char_extend _ (char_pair reg (lo p) (lo ha) (lo hd) u)
      (char_pair reg (fun i hi => top.1 i (hk.trans_le hi)) (lo ha) (lo hd)
        (high_row_off top ha hd))
  exact char_extend _ (kill hw h) (kill (D.below_add hw hm) h')

theorem plane_off {w : A} {i : J} {b : Bool}
    (no : ∀ v z, w ≠ D.plane i b v z) : outside_two w (D.value i b) (D.mark i) := by
  have zero {a c : A} (h : a + c = 0) : a = c :=
    add_right_cancel (h.trans (double_zero _).symm)
  refine ⟨?_,?_,?_,?_⟩
  · simpa [plane] using no 0 0
  · exact fun e => no 1 0 (by simpa [plane] using zero e)
  · exact fun e => no 0 1 (by simpa [plane] using zero e)
  intro e
  rw [add_assoc] at e
  exact no 1 1 (by simpa [plane] using zero e)

variable {j k i M : J} {b : Bool}

/-- Conditional on the mark of j being zero, a singleton must pass
its sign test. At a zero M-mark it must also pass both positive tests. -/
theorem mass_five (reg : D.Regular) (hh : D.Distinct)
    (test : Mask A → (J → Bool) → Prop)
    (sub : ∀ x s, test x s → D.PairEventAt x s j k i b)
    (low : D.ht i < D.ht j) {r t : A} (hr : D.Below D.n r) (ht : D.Below D.n t)
    (hz : D.E 0 (fun x => char (r+t) x *
      (miss (D.mark M) x * (miss (D.mark j) x *
      (miss (D.value i b) x * miss (D.mark i) x)))) = 0)
    (force : ∀ x s,test x s → x (D.mark M) = 0 → x r ≠ 0 ∧ x t ≠ 0) :
    64 * D.mean (fun x s => ind (test x s)) ≤ 5/2 := by
  let f := fun x : Mask A => miss (D.mark j) x * miss (D.value i b) x * miss (D.mark i) x
  let g := fun x : Mask A => f x * miss (D.mark M) x
  let h := fun x : Mask A => f x - g x + g x * ind (x r ≠ 0 ∧ x t ≠ 0)
  have mean : D.E 0 f = 1/8 :=
    D.disjoint_char reg.complete (D.mark_below j) (D.value_below i b) (D.mark_below i)
      (hh.nz j) (D.slot_ne _ _) (hh.nz i) (hh.sep j i b)
      (fun e => low.ne (congrArg D.ht (hh.inj e).symm)) (hh.sep i i b).symm
      (by rw [D.mark_partner]; exact hh.sep j i _)
  have half : D.E 0 f / 2 ≤ D.E 0 g :=
    D.E_halving_three reg.complete (D.mark_below j) (D.value_below i b) (D.mark_below i)
      (D.mark_below M)
  have pair : D.E 0 (fun x => g x * ind (x r ≠ 0 ∧ x t ≠ 0)) ≤ D.E 0 g / 4 :=
    both_positive_le_quarter reg (D.value_below i b) (D.mark_below i) (D.mark_below j)
      (D.mark_below M) hr ht hz
  have max : D.E 0 h ≤ 5/64 := by
    rw [show h = (fun x => f x - g x + g x * ind (x r ≠ 0 ∧ x t ≠ 0)) from rfl,
      D.E_add,D.E_sub]
    linarith only [mean,half,pair]
  have dom : D.mean (fun x s => ind (test x s)) ≤
      D.mean (fun x s => h x * ind (s i = b)) := by
    apply D.mean_mono
    intro x s
    have fn : 0 ≤ f x := mul_nonneg (mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1)
      (miss_bounds _ x).1
    by_cases live' : test x s
    · have hit := sub x s live'
      obtain ⟨hi,hv,hs⟩ := hit.2.2.2
      have one : f x = 1 := by simp [f,miss,ind,hit.1,hi,hv]
      rw [ind_oneP live',ind_oneP hs,mul_one]
      by_cases m : x (D.mark M) = 0
      · simp [h,g,one,ind_oneP (force x s live' m),miss,ind_oneP m]
      simp [h,g,one,miss,ind_zeroP m]
    rw [ind_zeroP live']
    refine mul_nonneg ?_ (ind_nonneg _)
    exact add_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right fn (miss_bounds _ x).2))
      (mul_nonneg (mul_nonneg fn (miss_bounds _ x).1) (ind_nonneg _))
  rw [D.coin_half] at dom
  linarith only [dom,max]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.mass_five
