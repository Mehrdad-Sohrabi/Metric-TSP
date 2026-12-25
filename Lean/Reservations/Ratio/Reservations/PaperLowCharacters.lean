import Reservations.PaperLowB

/-!
# Extra character tests at the free lower panel

The four possible translates of a vector modulo the lower plane
are itself and its sums with a, D₀, a'. We use these tests to
evaluate one mask bit conditional on up to four zeros. The last
two zeros need not be independent.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j}

theorem zero_sum {a b : A} (e : a+b = 0) : a = b :=
  add_right_cancel (e.trans (double_zero _).symm)

theorem outside_plane {r : A} (q : D.SinglePair j) (h : r ≠ 0)
    (ha : r ≠ D.value q.i q.b) (hd : r ≠ D.mark q.i) (ha' : r ≠ D.value q.i (!q.b)) :
    outside_two r (D.value q.i q.b) (D.mark q.i) := by
  refine ⟨h,fun e => ha (zero_sum e),fun e => hd (zero_sum e),fun e => ?_⟩
  rw [add_assoc,D.mark_partner] at e
  exact ha' (zero_sum e)

theorem outside_two.add₁ {r u v : A} (h : outside_two r u v) : outside_two (r+u) u v := by
  refine ⟨h.2.1,?_,h.2.2.2,?_⟩
  · rw [add_assoc,double_zero,add_zero];exact h.1
  rw [add_assoc r u,double_zero,add_zero];exact h.2.2.1

theorem outside_two.add₂ {r u v : A} (h : outside_two r u v) : outside_two (r+v) u v := by
  refine ⟨h.2.2.1,?_,?_,?_⟩
  · rw [add_right_comm];exact h.2.2.2
  · rw [add_assoc,double_zero,add_zero];exact h.1
  rw [add_right_comm r v,add_assoc,double_zero,add_zero];exact h.2.1

theorem outside_slot (hh : D.Distinct) (q : D.SinglePair j) {i : J} (ne : i ≠ q.i)
    (b : Bool) : outside_two (D.value i b) (D.value q.i q.b) (D.mark q.i) :=
  outside_plane q (D.value_nonzero _ _) (fun e => ne (D.slot_unique hh e).1)
    (hh.sep _ _ _).symm (fun e => ne (D.slot_unique hh e).1)

theorem fair_after_four (reg : D.Regular)
    {a d c m r : A} (ha : D.Below D.n a) (hd : D.Below D.n d)
    (hc : D.Below D.n c) (hm : D.Below D.n m) (hr : D.Below D.n r)
    (e₀ : outside_two r a d) (e₁ : outside_two (r+c) a d)
    (e₂ : outside_two (r+m) a d) (e₃ : outside_two (r+c+m) a d) :
    D.E 0 (fun x => miss a x * miss d x * miss c x * miss m x * miss r x) =
      D.E 0 (fun x => miss a x * miss d x * miss c x * miss m x) / 2 := by
  let f := fun x : Mask A => miss m x * (miss a x * miss d x)
  have h : D.E 0 (fun x => char r x * (miss c x * f x)) = 0 := by
    exact char_extend f
      (char_extend _ (char_pair reg hr ha hd e₀) (char_pair reg (D.below_add hr hm) ha hd e₂))
      (char_extend _ (char_pair reg (D.below_add hr hc) ha hd e₁)
        (char_pair reg (D.below_add (D.below_add hr hc) hm) ha hd e₃))
  have eq (x : Mask A) :
      miss a x * miss d x * miss c x * miss m x * miss r x =
      (miss a x * miss d x * miss c x * miss m x + char r x * (miss c x * f x))/2 := by
    rw [miss_char r]
    unfold f
    ring
  rw [funext eq,D.E_div,D.E_add,h,add_zero]

theorem couple_active (reg : D.Regular)
    {a d c m u v : A} (ha : D.Below D.n a) (hd : D.Below D.n d)
    (hc : D.Below D.n c) (hm : D.Below D.n m)
    (hu : D.Below D.n u) (hv : D.Below D.n v)
    (e₁ : D.E 0 (fun x => miss a x * miss d x * miss c x * miss m x * miss u x) =
      D.E 0 (fun x => miss a x * miss d x * miss c x * miss m x) / 2)
    (e₂ : D.E 0 (fun x => miss a x * miss d x * miss c x * miss m x * miss v x) =
      D.E 0 (fun x => miss a x * miss d x * miss c x * miss m x) / 2) :
    D.E 0 (fun x => miss a x * miss d x * miss c x * miss m x *
      ind (x u = 0 ∨ x v = 0)) ≤
      (3/4) * D.E 0 (fun x => miss a x * miss d x * miss c x * miss m x) := by
  let f := fun x : Mask A => miss a x * miss d x * miss c x * miss m x
  have eq (x : Mask A) : f x * ind (x u = 0 ∨ x v = 0) =
      f x * miss u x + f x * miss v x - f x * miss u x * miss v x := by
    by_cases a : x u = 0 <;> by_cases b : x v = 0 <;> simp [ind,miss,a,b]
  have ax := mask_five_half reg ha hd hc hm hu hv
  unfold f at eq
  rw [funext eq,D.E_sub,D.E_add]
  linarith only [ax,e₁,e₂]

end Reservations.Selection.System.Transfer
