import Reservations.PaperSourceTriple

/-!
# Two zero tests under one positive residual bit

If neither the residual nor its translate by the lower mark belongs
to the span of the two test rows, the positive residual bit still costs
a factor two. The two zero tests may be dependent. Character sums
avoid any need for a choice of complementary basis.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- A vector lies outside the span of two binary vectors. -/
def outside_two (a u v : A) : Prop :=
  a ≠ 0 ∧ a + u ≠ 0 ∧ a + v ≠ 0 ∧ a + u + v ≠ 0

theorem char_extend {a u : A} (f : Mask A → ℝ)
    (h₁ : D.E 0 (fun x => char a x * f x) = 0)
    (h₂ : D.E 0 (fun x => char (a+u) x * f x) = 0) :
    D.E 0 (fun x => char a x * (miss u x * f x)) = 0 := by
  have e (x : Mask A) : char a x * (miss u x * f x) =
      (char a x * f x + char (a+u) x * f x)/2 := by
    rw [miss_char,char_add]
    ring
  rw [funext e,D.E_div,D.E_add,h₁,h₂]
  norm_num

theorem char_single (reg : D.Regular) {a u : A}
    (ha : D.Below D.n a) (hu : D.Below D.n u)
    (hz : a ≠ 0) (hn : a+u ≠ 0) :
    D.E 0 (fun x => char a x * miss u x) = 0 := by
  have eq (x : Mask A) : char a x * miss u x = (char a x + char (a+u) x)/2 := by
    rw [miss_char,char_add]
    ring
  have h1 := D.fair_nonzero reg.complete ha hz
  have h2 := D.fair_nonzero reg.complete (D.below_add ha hu) hn
  unfold coeff at h1 h2
  rw [funext eq,D.E_div,D.E_add,h1,h2]
  norm_num

theorem char_pair (reg : D.Regular) {a u v : A}
    (ha : D.Below D.n a) (hu : D.Below D.n u) (hv : D.Below D.n v)
    (ho : outside_two a u v) :
    D.E 0 (fun x => char a x * (miss u x * miss v x)) = 0 :=
  char_extend (miss v) (char_single reg ha hv ho.1 ho.2.2.1)
    (char_single reg (D.below_add ha hu) hv ho.2.1 ho.2.2.2)

theorem mixed_triple_lower (reg : D.Regular) (hh : D.Distinct)
    {i : J} {r u v : A} (hr : D.Below D.n r) (hu : D.Below D.n u) (hv : D.Below D.n v)
    (ho : outside_two r u v) (hn : outside_two (r + D.mark i) u v) :
    1/16 ≤ D.E 0 (fun x => (1 - miss r x) *
      (miss (D.mark i) x * ind (x u = 0 ∧ x v = 0))) := by
  let F₀ := fun x : Mask A => miss (D.mark i) x * (miss u x * miss v x)
  have zero : D.E 0 (fun x => char r x * F₀ x) = 0 :=
    char_extend _ (char_pair reg hr hu hv ho)
      (char_pair reg (D.below_add hr (D.mark_below i)) hu hv hn)
  have half : 1/4 ≤ D.E 0 (fun x => miss (D.mark i) x * miss u x) := by
    have hs := D.E_halving reg.complete ({()} : Finset Unit) (fun _ => D.mark i)
      (fun _ _ => D.mark_below i) u hu
    simp only [prod_singleton,D.miss_mean,D.fair_mark hh reg.complete] at hs
    simp_rw [mul_comm (miss u _) (miss (D.mark i) _)] at hs
    linarith only [hs]
  have lower : 1/8 ≤ D.E 0 F₀ := by
    have hv' := D.E_halving_two reg.complete (D.mark_below i) hu hv
    unfold F₀
    simp_rw [←mul_assoc]
    linarith only [half,hv']
  have eq (x : Mask A) :
      (1 - miss r x) * (miss (D.mark i) x * ind (x u = 0 ∧ x v = 0)) =
      (F₀ x - char r x * F₀ x)/2 := by
    rw [ind_and,miss_char]
    unfold F₀ miss
    ring
  rw [funext eq,D.E_div,D.E_sub,zero]
  linarith only [lower]

theorem represented_nonzero {r : A} (rep : D.Represented r) : r ≠ 0 := by
  obtain ⟨i,k,u,v,lt,e⟩ := rep
  have ht := (D.repr_top u v lt e).2
  intro z
  rw [z,map_zero] at ht
  exact zero_ne_one ht

theorem off_row_pair {k t : J} {b c : Bool} {r : A}
    (lt : D.ht t < D.ht k) (e : r = D.value k b + D.value t c) :
    D.Represented r ∧ D.Represented (r + D.mark k) ∧ D.Represented (r + D.mark t) ∧
      D.Represented (r + D.mark k + D.mark t) := by
  have u : r + D.mark k = D.value k (!b) + D.value t c := by
    rw [e,add_right_comm,D.mark_partner]
  exact ⟨⟨k,t,b,c,lt,e⟩,⟨k,t,!b,c,lt,u⟩,
    ⟨k,t,b,!c,lt,by rw [e,add_assoc,D.mark_partner]⟩,
    ⟨k,t,!b,!c,lt,by rw [u,add_assoc,D.mark_partner]⟩⟩

theorem off_self {k t : J} {b c : Bool} {r : A}
    (lt : D.ht t < D.ht k) (e : r = D.value k b + D.value t c) :
    outside_two r (D.mark k) (D.mark t) := by
  obtain ⟨a,h,g,w⟩ := off_row_pair lt e
  exact ⟨represented_nonzero a,represented_nonzero h,represented_nonzero g,represented_nonzero w⟩

theorem off_lower {k t i : J} {b c : Bool} {r : A}
    (lt : D.ht t < D.ht k) (e : r = D.value k b + D.value t c)
    (no : ¬D.Represented (D.mark i)) :
    outside_two (r + D.mark i) (D.mark k) (D.mark t) := by
  obtain ⟨a,h,g,w⟩ := off_row_pair lt e
  have ne {x : A} (hx : D.Represented x) : x + D.mark i ≠ 0 := by
    intro eq
    have hh : x = D.mark i := add_right_cancel (eq.trans (double_zero _).symm)
    exact no (hh ▸ hx)
  refine ⟨ne a,?_,?_,?_⟩
  · rw [add_right_comm];exact ne h
  · rw [add_right_comm];exact ne g
  rw [add_right_comm r,add_right_comm (r + D.mark k)]
  exact ne w

variable [Fintype J]
theorem stage_two_mass (reg : D.Regular) (hh : D.Distinct) {j : J} (q : D.SinglePair j)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    {k t : J} {d e : Bool} (lt : D.ht t < D.ht k)
    (eq : row q = D.value k d + D.value t e)
    (off : outside_two (row q + D.mark q.i) (D.mark k) (D.mark t)) (b C : Bool) :
    1/128 ≤ D.stageMean j b C false (fun x s =>
      (Profile.single q).event 33 x s * ind (x (D.mark k) = 0 ∧ x (D.mark t) = 0)) := by
  have lo : D.Below (D.ht q.i) (row q) := D.translate _ top _
  have kt := D.lower_top (D.repr_top d e lt eq) lo
  let Y : Draw J A := fun x _ => ind (x (D.mark k) = 0 ∧ x (D.mark t) = 0)
  have m (i : J) (hi : D.ht i ≤ D.ht q.i) :
      D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss (D.mark i) x) :=
    (Readable.mask (show D.Below (D.ht q.i) (D.mark i) from
      fun l hl => D.mark_lower i l (hi.trans hl))).comp (fun y => ind (y = 0))
  have hy : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s) := by
    simp only [Y,ind_and]
    exact (m q.i le_rfl).comp₂ ((m k kt.le).comp₂ (m t (lt.trans kt).le) (fun a c => a*c))
      (fun a c => a*c)
  have x := stage_row_B reg hh q hpc lo Y hy b C
  unfold Y at x
  rw [x,D.mean_ignore]
  have hr : D.Below D.n (row q) := fun n hn => lo n ((D.bound q.i).le.trans hn)
  have mass := mixed_triple_lower reg hh hr (D.mark_below k) (D.mark_below t) (off_self lt eq) off
  linarith only [mass]

end Reservations.Selection.System.Transfer
