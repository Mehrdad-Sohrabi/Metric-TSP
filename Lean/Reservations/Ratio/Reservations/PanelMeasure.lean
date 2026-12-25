import Reservations.Means

/-!
# Uniform local marginals of the signed masks

Character orthogonality proves the exact finite expectation of any table
on independent lower rows. Independent orientation draws are then reduced
to the specified set of coordinates by an explicit bit-flip symmetry.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity
open scoped Classical
set_option maxHeartbeats 900000

variable {R U J I A : Type} [AddCommGroup A] [Module F A]

namespace LocalBits

def phase (a : F) : ℝ := if a = 0 then 1 else -1

theorem phase_add (a b : F) : phase (a+b) = phase a * phase b := by
  have h : (1+1:F) = 0 := by decide
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    first | (rw [h]; norm_num [phase]) | norm_num [phase]

theorem phase_sq (a : F) : phase a * phase a = 1 := by
  rw [← phase_add,double_zero]
  simp [phase]

variable [Fintype R]

def form (u v : R → F) : F := ∑ i,u i * v i

theorem shifted (i : R) (u v : R → F) :
    form (u + (fun j => if j = i then 1 else 0)) v = form u v + v i := by
  simp [form,add_mul,ite_mul,sum_add_distrib]

theorem orthogonal (v w : R → F) :
    ∑ u, phase (form u v) * phase (form u w) =
      if v = w then (Fintype.card (R → F) : ℝ) else 0 := by
  by_cases h : v = w
  · subst w
    simp [phase_sq]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let e := fun j => if j = i then (1:F) else 0
  let f := fun u => phase (form u v) * phase (form u w)
  have neg : phase (v i) * phase (w i) = -1 := by
    rw [← phase_add]
    exact ite_eq_right (fun h' => hi (add_right_cancel (h'.trans (double_zero _).symm)))
  have flip (u) : f (u + e) = -f u := by
    unfold f e
    rw [shifted,shifted,phase_add,phase_add,mul_mul_mul_comm,neg]
    ring
  have inv := Equiv.sum_comp (Equiv.addRight e) f
  change (∑ u, f (u+e)) = ∑ u,f u at inv
  simp only [flip,sum_neg_distrib] at inv
  change ∑ u, f u = 0
  linarith

def observe (r : R → A) (x : Mask A) := fun i => x (r i)

theorem char_form (r : R → A) (x : Mask A) (u : R → F) :
    phase (form u (observe r x)) = char (combination r u) x := by
  change phase _ = phase (x (combination r u))
  apply congrArg phase
  simp [form,observe,combination,map_sum]

end LocalBits

namespace System
open LocalBits
variable (D : System I J A) [Fintype R]

/-- The independent rows (over the binary field) are all below the
last coordinate examined by the mask scan. -/
structure Fresh (r : R → A) : Prop where
  inj : Function.Injective (combination r)
  bounded : ∀ i, D.Below D.n (r i)

theorem uniform_char (complete : D.Coordinates) {r : R → A} (fresh : D.Fresh r)
    (u : R → F) :
    D.E 0 (fun x => phase (form u (observe r x))) = if u = 0 then 1 else 0 := by
  by_cases h : u = 0
  · subst u
    simp [form,phase,D.E_const]
  have ne : combination r u ≠ 0 := fun hz => h (fresh.inj (hz.trans (map_zero _).symm))
  have low : D.Below D.n (combination r u) := by
    intro k hk
    change D.test k (∑ i,u i • r i) = 0
    simp [map_sum,map_smul,fun i => fresh.bounded i k hk]
  rw [ite_eq_right h]
  simp only [char_form]
  exact D.fair_nonzero complete low ne

theorem uniform_atom (complete : D.Coordinates) {r : R → A} (fresh : D.Fresh r)
    (w : R → F) :
    D.E 0 (fun x => if observe r x = w then (Fintype.card (R → F) : ℝ) else 0) = 1 := by
  have aux (x : Mask A) : (if observe r x = w then (Fintype.card (R → F) : ℝ) else 0) =
      ∑ u, phase (form u (observe r x)) * phase (form u w) := (orthogonal _ _).symm
  rw [funext aux]
  rw [D.E_sum 0 univ (fun u x => phase (form u (observe r x)) * phase (form u w))]
  simp only [D.E_mul',D.uniform_char complete fresh,ite_mul,one_mul,zero_mul]
  simp [phase,form]

theorem uniform_table (complete : D.Coordinates) {r : R → A} (fresh : D.Fresh r)
    (g : (R → F) → ℝ) :
    D.E 0 (fun x => g (observe r x)) =
      (∑ w,g w)/(Fintype.card (R → F) : ℝ) := by
  have hp : (Fintype.card (R → F) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hp,← D.E_mul']
  have eq (x : Mask A) : g (observe r x) * Fintype.card (R → F) =
      ∑ w, g w * if observe r x = w then (Fintype.card (R → F) : ℝ) else 0 := by
    simp [mul_ite]
  rw [funext eq]
  rw [D.E_sum 0 univ (fun w x => g w * if observe r x = w then (Fintype.card (R → F) : ℝ) else 0)]
  simp only [D.E_mul,D.uniform_atom complete fresh,mul_one]

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.uniform_table

namespace Reservations.Selection
open Finset Parity
open scoped Classical
variable {U J R I A : Type}

def rotate (t : U → Bool) : (U → Bool) ≃ (U → Bool) where
  toFun w := fun i => t i ^^ w i
  invFun w := fun i => t i ^^ w i
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

variable [Fintype U] [Fintype J]

open _root_.Reservations.Selection.System
theorem orientations (j : U → J) (hj : Function.Injective j) (g : (U → Bool) → ℝ) :
    (∑ s : J → Bool, g (s ∘ j)) / samples J = (∑ w, g w)/samples U := by
  have eq (w : U → Bool) :
      (∑ s : J → Bool, g (s ∘ j)) = ∑ s : J → Bool, g (rotate (s ∘ j) w) := by
    let t := Function.extend j w (fun _ => false)
    rw [← Equiv.sum_comp (rotate t) (fun s => g (s ∘ j))]
    refine sum_congr rfl fun s _ => congrArg g ?_
    funext i
    simp [rotate,t,hj.extend_apply,Bool.xor_comm]
  have h := sum_congr (s₁ := univ) rfl (fun w _ => eq w)
  rw [sum_const, sum_comm (s := (univ : Finset (U → Bool))) (t := (univ : Finset (J → Bool)))] at h
  have hh (s : J → Bool) : ∑ w, g (rotate (s ∘ j) w) = ∑ w,g w :=
    Equiv.sum_comp (rotate (s ∘ j)) g
  simp only [hh,sum_const,nsmul_eq_mul,card_univ] at h
  rw [div_eq_div_iff samples_pos.ne' samples_pos.ne']
  unfold samples
  simpa only [mul_comm] using h

namespace System
open LocalBits
variable [AddCommGroup A] [Module F A] [Fintype R] (D : System I J A)

/-- Exact joint law of local uniform bits and local independent orientations.
The test function can be any real-valued table lookup. -/
theorem local_table (complete : D.Coordinates) {r : R → A} (fresh : D.Fresh r)
    (j : U → J) (hj : Function.Injective j) (g : (R → F) → (U → Bool) → ℝ) :
    D.mean (fun x s => g (observe r x) (s ∘ j)) =
      (∑ w, ∑ t,g w t)/(Fintype.card (R → F)*samples U) := by
  unfold mean
  simp only [orientations j hj]
  rw [D.E_div,D.uniform_table complete fresh (fun w => ∑ t,g w t)]
  ring

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.local_table
