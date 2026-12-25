import Reservations.ManuscriptExclusions
import Mathlib.Logic.Equiv.Prod

/-!
# Independent optional witness trials of §13
There is one four-bit word per owner and designation. Conditioning on all
the other words leaves exactly five accepting choices among sixteen.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Classical
set_option maxHeartbeats 1250000
abbrev TrialWords (J : Type) := (J × Bool) → Fin 16

namespace TrialWords
variable {J : Type}
def includeExtra (ω : TrialWords J) (j : J) (b : Bool) : Prop :=
  (ω (j,b)).val < 5

variable [Fintype J]
def weight (_ : TrialWords J) : ℝ := (Fintype.card (TrialWords J) : ℝ)⁻¹

theorem weight_pos (ω : TrialWords J) : 0 < weight ω := by
  unfold weight
  have h : 0 < Fintype.card (TrialWords J) := Fintype.card_pos
  positivity

theorem weight_sum : ∑ ω : TrialWords J, weight ω = 1 := by
  have h : (Fintype.card (TrialWords J) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [weight,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ h]

private theorem words :
    (∑ u : Fin 16, ind (u.val < 5)) = 5 := by
  norm_num [ind,Fin.sum_univ_succ]

theorem independent (j : J) (b : Bool) (f : TrialWords J → ℝ)
    (free : ∀ ω ω' : TrialWords J, (∀ i, i ≠ (j,b) → ω i = ω' i) → f ω = f ω') :
    (∑ ω, weight ω * (ind (includeExtra ω j b) * f ω)) =
      (5/16)*(∑ ω, weight ω * f ω) := by
  let E := Equiv.funSplitAt (j,b) (Fin 16)
  let g := fun y => f (E.symm (0,y))
  have fg (ω : TrialWords J) : f ω = g (E ω).2 := by
    apply free
    intro i hi
    let k : {i // i ≠ (j,b)} := ⟨i,hi⟩
    have h := congrArg (fun u => u.2 k) (E.apply_symm_apply (0,(E ω).2))
    exact h.symm
  have move (l : Fin 16 → ℝ) :
      (∑ ω, weight (J := J) ω * (l (ω (j,b)) * f ω)) =
      (Fintype.card (TrialWords J) : ℝ)⁻¹ * ((∑ u, l u) * ∑ y, g y) := by
    simp only [weight]
    rw [← mul_sum]
    congr 1
    trans ∑ u : Fin 16 × ({i // i ≠ (j,b)} → Fin 16), l u.1 * g u.2
    · exact Fintype.sum_equiv E _ _ fun ω => by rw [fg];rfl
    · rw [Fintype.sum_prod_type,sum_mul_sum]
  have h := move (fun u => ind (u.val < 5))
  rw [words] at h
  have h' := move (fun _ => 1)
  simp only [one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h'
  unfold includeExtra
  rw [h,h']
  push_cast
  ring

theorem probability (j : J) (b : Bool) :
    (∑ ω : TrialWords J, weight ω * ind (includeExtra ω j b)) = 5/16 := by
  simpa only [mul_one,weight_sum] using independent j b (fun _ => 1) (by intros;rfl)

end TrialWords
end Reservations.Selection.System
