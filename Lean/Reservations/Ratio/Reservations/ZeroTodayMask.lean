import Reservations.ZeroTodayMoments

/-!
# §13. A feasible binary mask pattern has a definite mass

The product of homogeneous tests keeps at least half of its mass for
each added equation. A witness taking the last row to one makes the
character of that row orthogonal to the homogeneous product.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {ι : Type} {r : A}

theorem no_character (reg : D.Regular) (s : Finset ι) (a : ι → A)
    (below : ∀ i ∈ s,D.Below D.n (a i)) (v : Mask A) (vanish : ∀ i ∈ s,v (a i) = 0)
    (hr : D.Below D.n r) (active : v r ≠ 0) :
    D.E 0 (fun x => char r x * ∏ i ∈ s, miss (a i) x) = 0 := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    simp only [prod_empty,mul_one]
    exact D.fair_nonzero reg.complete hr (fun h => active (by rw [h,map_zero]))
  | insert i s off ih =>
    simp only [prod_insert off]
    have h {z : A} (hz : D.Below D.n z) (nz : v z ≠ 0) := ih (fun y t => below y (mem_insert_of_mem t))
      (fun y t => vanish y (mem_insert_of_mem t)) hz nz
    refine char_extend _ (h hr active) (h (D.below_add hr (below _ (mem_insert_self _ _))) ?_)
    rw [map_add,vanish _ (mem_insert_self _ _),add_zero]
    exact active

theorem homogeneous_lower (reg : D.Regular) (s : Finset ι) (a : ι → A)
    (below : ∀ i ∈ s,D.Below D.n (a i)) :
    1 / 2^s.card ≤ D.E 0 (fun x => ∏ i ∈ s, miss (a i) x) := by
  induction s using Finset.induction_on with
  | empty => simp [D.E_const]
  | insert i s off ih =>
    simp only [prod_insert off,card_insert_of_notMem off,pow_succ]
    have b : ∀ y ∈ s,D.Below D.n (a y) := fun y t => below y (mem_insert_of_mem t)
    refine le_trans ?_ (D.E_halving reg.complete s a b (a i) (below i (mem_insert_self ..)))
    rw [←div_div]
    exact div_le_div_of_nonneg_right (ih b) (by norm_num)

theorem mask_lower (reg : D.Regular) (s : Finset ι) (a : ι → A)
    (below : ∀ i ∈ s,D.Below D.n (a i)) (v : Mask A) (vanish : ∀ i ∈ s,v (a i) = 0)
    (hr : D.Below D.n r) (active : v r ≠ 0) :
    1 / 2^(s.card+1) ≤ D.E 0 (fun x => (∏ i ∈ s, miss (a i) x) * ind (x r ≠ 0)) := by
  have kill := no_character reg s a below v vanish hr active
  have eq (x : Mask A) : (∏ i ∈ s, miss (a i) x) * ind (x r ≠ 0) =
      ((∏ i ∈ s, miss (a i) x) - char r x * (∏ i ∈ s, miss (a i) x))/2 := by
    rcases binary (x r) with h|h <;> norm_num [ind,char,h]
  rw [funext eq,D.E_div,D.E_sub,kill,sub_zero,pow_succ,←div_div]
  exact div_le_div_of_nonneg_right (homogeneous_lower reg s a below) (by norm_num)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.mask_lower
