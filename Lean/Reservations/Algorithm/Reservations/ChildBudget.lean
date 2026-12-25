import Reservations.TwinRebate

/-!
# Transport of the parent's debit into either conditional child state

Dropping the child's mark condition leaves precisely two fair fresh bits,
its slot bit and designation. The unconditioned parent reserve already
contains the B-state indicator, which contributes the factor one half.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1300000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
  {j i : J} {p : D.Profile i}

theorem early_coin {f : Draw J A} (h : D.early j f) (b : Bool) :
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

theorem early_stage {f : Draw J A} (h : D.early j f) (nn : ∀ x s, 0 ≤ f x s) (b C : Bool) :
    D.stageMean j b C false f ≤ 2*D.mean f := by
  let u := fun (x : Mask A) s => ind (s j ≠ b) * f x s
  have he : D.mean u = D.mean f/2 := early_coin h b
  have hf : D.mean (fun x s => miss (D.value j b) x*u x s) = D.mean u/2 := by
    apply D.half_slot j b
    intro s k hk x
    simp only [u,h.1 s k hk x]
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

namespace SingleSources
variable (a : SingleSources p)

theorem reserve_early (hi : D.ht i < D.ht j) (h : D.early j a.excessB) :
    D.early j a.B_reserve := by
  constructor
  · intro s k hk x
    simp only [B_reserve,rebateB,takeFee,LinearMap.add_apply,D.mark_lower i k (by omega),
      (D.top i false).1 k (by omega),add_zero,h.1 s k hk x]
  · intro x s
    simp only [B_reserve,rebateB,takeFee,h.2 x s]

theorem child_budget (hi : D.ht i < D.ht j) (h : D.early j a.excessB)
    (free : CoinFree i a.excessB) (b C : Bool) :
    D.stageMean j b C false a.B_reserve ≤ 1/128 := by
  apply (early_stage (a.reserve_early hi h) a.B_reserve_nn b C).trans
  rw [a.reserve_mean free]
  unfold Totals.takeB
  linarith only [a.numbers.beta]

end SingleSources
end Reservations.Selection.System
#print axioms Reservations.Selection.System.SingleSources.child_budget
