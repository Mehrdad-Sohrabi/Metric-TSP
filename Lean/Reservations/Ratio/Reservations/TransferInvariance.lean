import Reservations.TransferSlide
import Reservations.ChildBudget

/-!
# Conditional estimates under one corrected translation

Rather than changing every higher coordinate, the child estimate
only requires a flip at the child's own pivot. The extra term in a
conditional lower bound is one quarter of the mean absolute change.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {k : ℕ} {a : A} {δ : Mask A}

def Balanced (D : System I J A) (j : J) (f : Draw J A) :=
  (∀ {δ : Mask A}, Shift D (D.ht j) δ → ∀ x s, f (x+δ) s = f x s) ∧ CoinFree j f

theorem balanced_of_early {f : Draw J A} (h : D.early j f) : Balanced D j f :=
  ⟨fun {δ} z x s => z.prior (fun x => f x s) (h.1 s) x,h.2⟩

namespace Shift
variable (h : Shift D k δ) (ht : D.Top k a)
include h ht

theorem opposite (x : Mask A) (c : Bool) :
    ind (decide ((x+δ) a = 0) = c) + ind (decide (x a = 0) = c) = 1 := by
  rw [LinearMap.add_apply,h.pivot _ ht]
  rcases binary (x a) with e|e <;> rw [e] <;> cases c <;> simp [ind,double_zero]

theorem half (c : Bool) {f : Draw J A} (fixed : ∀ x s, f (x+δ) s = f x s) :
    D.mean (fun x s => ind (decide (x a = 0) = c) * f x s) = D.mean f / 2 := by
  let g : Draw J A := fun x s => ind (decide (x a = 0) = c) * f x s
  have eq : (fun x s => g (x+δ) s + g x s) = f := by
    funext x s
    unfold g
    rw [fixed,← add_mul,h.opposite ht,one_mul]
  have law := congrArg D.mean eq
  rw [D.mean_add,h.mean g] at law
  change D.mean g = _
  linarith only [law]

theorem lower (f : Draw J A) :
    D.mean f / 2 - D.mean (fun x s => |f (x+δ) s - f x s|) / 4 ≤
      D.mean (fun x s => miss a x * f x s) := by
  let g : Draw J A := fun x s => miss a x * f x s
  have point (x : Mask A) (s : J → Bool) :
      (f (x+δ) s + f x s) - |f (x+δ) s - f x s| ≤
        2 * (g (x+δ) s + g x s) := by
    have eq : miss a (x+δ) + miss a x = 1 := by simpa [miss] using h.opposite ht x true
    unfold g
    by_cases e : x a = 0
    · have m : miss a x = 1 := by simp [miss,ind,e]
      rw [m,show miss a (x+δ) = 0 by linarith only [eq,m],zero_mul,one_mul]
      linarith only [le_abs_self (f (x+δ) s - f x s)]
    have m : miss a x = 0 := by simp [miss,ind,e]
    rw [m,show miss a (x+δ) = 1 by linarith only [eq,m],zero_mul,one_mul]
    linarith only [neg_le_abs (f (x+δ) s - f x s)]
  have d := D.mean_mono point
  rw [D.mean_sub,D.mean_add,h.mean f,D.mean_mul,D.mean_add,h.mean g] at d
  change _ ≤ D.mean g
  linarith only [d]
end Shift

theorem balanced_coin {f : Draw J A} (h : Balanced D j f) (b : Bool) :
    D.mean (fun x s => ind (s j ≠ b) * f x s) = D.mean f/2 := by
  let u := fun (x : Mask A) s => ind (s j ≠ b) * f x s
  have he : (fun x s => u x s + u x (flip j s)) = f := by
    funext x s
    simp only [u,h.2 x s]
    cases b <;> cases hs : s j <;> simp [ind,flip,hs]
  have ht := congrArg D.mean he
  rw [D.mean_add,D.mean_flip] at ht
  change D.mean u = _
  linarith only [ht]

theorem balanced_stage {f : Draw J A} (h : Balanced D j f) (nn : ∀ x s, 0 ≤ f x s) (b C : Bool) :
    D.stageMean j b C false f ≤ 2*D.mean f := by
  let u := fun (x : Mask A) s => ind (s j ≠ b) * f x s
  have he : D.mean u = D.mean f/2 := balanced_coin h b
  have hf : D.mean (fun x s => miss (D.value j b) x*u x s) = D.mean u/2 := by
    obtain ⟨δ,z⟩ := shift_exists D (D.ht j) (D.bound j)
    have fixed : ∀ x s, u (x+δ) s = u x s := fun x s => by simp only [u,h.1 z x s]
    simpa [miss] using z.half (D.top j b) true fixed
  cases C
  · have hle : D.stageMean j b false false f ≤
        8 * D.mean (fun x s => u x s - miss (D.value j b) x*u x s) := by
      apply mul_le_mul_of_nonneg_left (D.mean_mono ?_) (by norm_num)
      intro x s
      by_cases hm : x (D.mark j) = 0 <;> by_cases hv : x (D.value j b) = 0 <;>
        by_cases hs : s j = b <;> simp [u,stage,ind,miss,hm,hv,hs,nn x s]
    rw [D.mean_sub,hf] at hle
    linarith only [he,hle]
  · have hle : D.stageMean j b true false f ≤
        8 * D.mean (fun x s => miss (D.value j b) x*u x s) := by
      apply mul_le_mul_of_nonneg_left (D.mean_mono ?_) (by norm_num)
      intro x s
      by_cases hm : x (D.mark j) = 0 <;> by_cases hv : x (D.value j b) = 0 <;>
        by_cases hs : s j = b <;> simp [u,stage,ind,miss,hm,hv,hs,nn x s]
    linarith only [he,hf,hle]
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.balanced_stage
