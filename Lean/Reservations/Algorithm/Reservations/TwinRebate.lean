import Reservations.Incident

/-!
# Interchanging the two slots at a parent

A source independent of the parent's designation is scaled by the
same fraction for either side. This permits a single real withdrawal
to appear in both child inequalities.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1250000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
  {j : J} {p : D.Profile j}

def CoinFree (j : J) (g : Draw J A) := ∀ x s, g x (flip j s) = g x s

omit [Fintype J] in
theorem stage_swap (j : J) (x : Mask A) (s : J → Bool) (b C pos : Bool) :
    D.stage j (!b) C pos x (flip j s) = D.stage j b C pos x s := by
  by_cases hm : x (D.mark j) = 0
  · rw [stage,stage,active_bit (!b) b hm]
    simp [flip]
  · simp [stage,ind,hm]

theorem opposite_mean {f : Draw J A} (h : CoinFree j f) (b C pos : Bool) :
    D.stageMean j (!b) C pos f = D.stageMean j b C pos f := by
  rw [stageMean,← D.mean_flip j]
  simp only [stage_swap,h _ _,stageMean]

namespace SingleSources
variable (a : SingleSources p)

theorem B_opp (h : CoinFree j a.excessB) (b C : Bool) (x : Mask A) (s : J → Bool) :
    a.rebateB (!b) C x s = a.rebateB b C x s := by
  simp only [rebateB,takeFee,opposite_mean h b]

theorem C_opp (h : CoinFree j a.excessC) (b C : Bool) (x : Mask A) (s : J → Bool) :
    a.rebateC (!b) C x s = a.rebateC b C x s := by
  simp only [rebateC,takeFee,opposite_mean h b]

theorem B_same (h : CoinFree j a.excessB) (b C : Bool) (x : Mask A) (s : J → Bool) :
    a.rebateB b C x s = a.rebateB false C x s := by
  cases b
  · rfl
  · exact a.B_opp h false C x s

theorem C_same (h : CoinFree j a.excessC) (b C : Bool) (x : Mask A) (s : J → Bool) :
    a.rebateC b C x s = a.rebateC false C x s := by
  cases b
  · rfl
  · exact a.C_opp h false C x s

theorem B_free (h : CoinFree j a.excessB) : CoinFree j (a.rebateB false false) := by
  intro x s
  simp only [rebateB,takeFee,h _ _]

theorem C_free (h : CoinFree j a.excessC) : CoinFree j (a.rebateC false true) := by
  intro x s
  simp only [rebateC,takeFee,h _ _]

def B_reserve (a : SingleSources p) (x : Mask A) (s : J → Bool) :=
  ind (x (D.mark j) = 0 ∧ x (D.value j false) = 1)*a.rebateB false false x s

theorem B_reserve_nn (x : Mask A) (s : J → Bool) : 0 ≤ a.B_reserve x s :=
  mul_nonneg (ind_nonneg _) (a.rebateB_limits false false x s).1

theorem reserve_mean (h : CoinFree j a.excessB) :
    2*D.mean a.B_reserve = a.numbers.takeB/2 := by
  have he : a.B_reserve = fun x s =>
      D.stage j false false false x s*a.rebateB false false x s +
      D.stage j true false false x s*a.rebateB true false x s := by
    funext x s
    rw [a.B_same h true]
    by_cases hm : x (D.mark j) = 0
    · unfold stage B_reserve
      rw [active_bit true false hm]
      rcases binary (x (D.value j false)) with e|e <;> cases hs : s j <;> simp [hm,e,ind,hs]
    · simp [B_reserve,stage,hm,ind]
  rw [he,D.mean_add]
  have hv := a.B_mean false false
  have hp := a.B_mean true false
  unfold stageMean at hp hv
  linarith only [hv,hp]

end SingleSources
end Reservations.Selection.System
#print axioms Reservations.Selection.System.SingleSources.reserve_mean
