import Reservations.ZeroNextLastMask

/-!
# §13. The last shifted coefficient

A witness on the six homogeneous equations gives mask mass at least
1/128 before the singleton sign test. The resulting rebate is 1/8.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}


theorem available_probability (reg : D.Regular) {B : Arm D j M p}
    (yes : ∃ x, availableOn i d B x) :
    1/128 ≤ D.E 0 (fun x => ind (availableOn i d B x)) := by
  obtain ⟨x,hj,hi,hk,hm,hu,ht,on⟩ := yes
  let v : Fin 6 → A := ![D.mark j,D.value i d,D.mark i,D.mark M,D.mark B.u,D.mark B.t]
  have off : ∀ k ∈ univ, x (v k) = 0 := by
    intro k _
    fin_cases k <;> first | exact hj | exact hi | exact hk | exact hm | exact hu | exact ht
  have below : ∀ k ∈ univ, D.Below D.n (v k) := by
    intro k _
    fin_cases k <;> first | exact D.mark_below _ | exact D.value_below _ _
  have mass := mask_lower reg univ v below x off
    (D.below_add (D.mark_below j) (D.value_below M p)) on
  have eq (y : Mask A) : (∏ k, miss (v k) y) * ind (y (remRow D j M p) ≠ 0) =
      ind (availableOn i d B y) := by
    simp only [availableOn,ticketMask,Fin.prod_univ_succ,v,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.prod_univ_zero,mul_one,miss,←ind_and]
    exact ind_iff (by tauto)
  rw [←funext eq]
  exact le_trans (by norm_num) mass

variable [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D)
include reg hh hg

theorem last_arms (h : Higher D j M p) {B : Arm D j M p} (s : lastShift B) :
    ∃ W X : Arm D j M (!p), W.t ≠ X.t ∧ clearArm B W := by
  obtain ⟨W,X,wx⟩ := double_arms hh (last_shape reg hh hg h s).2
  rcases find_clear reg hh hg h B W X wx with clear|clear
  · exact ⟨W,X,wx,clear⟩
  exact ⟨X,W,wx.symm,clear⟩

theorem last_cost (h : Higher D j M p) {B : Arm D j M p}
    (s : lastShift B) (k : J) (Z : D.Family) : cost Z j k (lowerSlot B) ≤ 23/8 := by
  obtain ⟨W,X,wx,ok⟩ := last_arms reg hh hg h s
  have credit := available_probability reg (clear_available reg hh h s ok)
  have price := triple_credit reg hh h.top (B.lt.trans (arm_lt h.top B)) W k B.b
  apply (cost_upper Z k B.t B.b h.owner).trans
  linarith only [price,credit]

include ex in
theorem last_single (h : Higher D j M p) {B : Arm D j M p}
    (s : lastShift B) {r : J × Bool} (edge : boundary D k j r) (one : ¬twoSides D M k) :
    cost Z j k r ≤ 23/8 := by
  by_cases high : 9/4 < cost Z j k r
  · rw [last_location hh reg ex h s edge one high]
    exact last_cost reg hh hg h s k Z
  exact (not_lt.mp high).trans (by norm_num)

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.last_single
