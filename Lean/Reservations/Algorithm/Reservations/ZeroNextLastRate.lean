import Reservations.ZeroNextLastCost
/-!
# §13. Three-arm estimate in the last shift

The crossing and lower intersections remove 1/64 and 1/32
from the three individual ceilings. Their payments add even
when the three tests are simultaneously available.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}


theorem Signs.path_three {a b c : Event J}
    (ta : Toggles a M) (tb : Toggles b M) (tc : Toggles c M)
    (ab : Separate a b) (bc : Separate b c) (P Q R : Prop) :
    chance (fun s => P ∧ a s ∨ Q ∧ b s ∨ R ∧ c s) +
      (ind (P ∧ Q) + ind (Q ∧ R))/4 ≤ (ind P + ind Q + ind R)/2 := by
  by_cases h : P <;> by_cases l : Q <;> by_cases r : R <;>
    simp only [h,l,r,true_and,false_and,false_or,or_false,
      ind_oneP True.intro,ind_zeroP (not_false),chance_empty,
      half ta,half tb,half tc,two ta tb ab,two tb tc bc]
  all_goals norm_num
  all_goals first | exact bound _ | (apply le_trans (add_le_add_left (bound _) _); norm_num)

theorem combine_path (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (B : Arm D j M p) (W X : Arm D j M (!p)) (wx : W.t ≠ X.t)
    (one : ¬twice D (remRow D j M p)) :
    tripleRate D j + 2 * (sharedProb B W + sharedProb W X) ≤ 3/8 := by
  let ev := fun x s => panel D j M p x s ∨ panel D j M (!p) x s
  have first (x s) : panel D j M p x s ↔ takes B x s := by
    constructor
    · rintro ⟨Y,t⟩
      rw [Y.unique_single hh one B] at t
      exact t
    exact fun t => ⟨B,t⟩
  have hits (x) : ev x = fun s =>
      ticketMask B x ∧ ticketSign B s ∨
      ticketMask W x ∧ ticketSign W s ∨ ticketMask X x ∧ ticketSign X s := by
    ext s
    simp only [ev,first,side_iff hh W X wx,ticket_parts]
  have dom (x : Mask A) : miss (D.mark j) x * Signs.chance (ev x) +
      (miss (D.mark j) x * ind (ticketMask B x ∧ ticketMask W x) +
       miss (D.mark j) x * ind (ticketMask W x ∧ ticketMask X x))/4 ≤
      (miss (D.mark j) x * ind (ticketMask B x) +
       miss (D.mark j) x * ind (ticketMask W x) + miss (D.mark j) x * ind (ticketMask X x))/2 := by
    rw [hits x]
    simp only [←mul_add,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (miss_bounds _ x).1
    exact Signs.path_three (sign_top top B) (sign_top top W) (sign_top top X)
      (sign_cross top B W (ordered_lower reg hh low B W)) (sign_side top W X wx) _ _ _
  have sum := D.ev_mono 0 (by intro; simp) D.n dom
  change D.E 0 _ ≤ D.E 0 _ at sum
  simp only [D.E_add,D.E_div] at sum
  have ub {q : Bool} (T : Arm D j M q) : maskProb D j (ticketMask T) ≤ 1/32 :=
    (ticket_mean top T).symm.le.trans (arm_upper reg hh top no T)
  have uni := rate_union top p
  rw [sign_charge ev] at uni
  have b := ub B
  have w := ub W
  have z := ub X
  unfold sharedProb maskProb at *
  linarith only [sum,uni,b,w,z]

theorem last_rate [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (h : Higher D j M p) {B : Arm D j M p} (s : lastShift B) :
    tripleRate D j ≤ 21/64 := by
  obtain ⟨W,X,wx,ok⟩ := last_arms reg hh hg h s
  have overlap := compatible_cross reg (mask_cross h.top B W (ordered_lower reg hh h.low B W)
    (clear_cross hh s ok X wx))
  have base := combine_path reg hh h.top h.no h.low B W X wx (last_shape reg hh hg h s).1
  linarith only [base,overlap,lower_shared reg hh h B W X]

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.last_rate
