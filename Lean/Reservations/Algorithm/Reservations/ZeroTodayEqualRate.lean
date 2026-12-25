import Reservations.ZeroTodayRows

/-!
# §13. Noncomplementary sums of equal height

If the rate exceeds 1/4, one arm has two representations and the
other has one. The first two tickets cost at most 7/32. The third
costs at most 1/8 and overlaps one of the first two by at least 1/32.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2900000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c f : J} {p a b d e q : Bool}

theorem rate_double (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j) (p : Bool) :
    rate D j M p ≤ 1/4 := by
  by_cases twice' : twice D (remRow D j M p)
  swap
  · exact (single_bound reg hh top no twice').trans (by norm_num)
  obtain ⟨u,h⟩ := twice'
  obtain ⟨c,b,lt,r⟩ := h true
  obtain ⟨f,e,lt',r'⟩ := h false
  let B : Arm D j M p := ⟨u,c,true,b,lt,r⟩
  let C : Arm D j M p := ⟨u,f,false,e,lt',r'⟩
  have bound : rate D j M p ≤
      4 * (D.chargeMean j (fun x s => ind (takes B x s)) +
        D.chargeMean j (fun x s => ind (takes C x s))) := by
    rw [←D.charge_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply D.charge_mono
    intro x s
    by_cases ev : panel D j M p x s
    swap
    · rw [ind_zeroP ev]; exact add_nonneg (ind_nonneg _) (ind_nonneg _)
    obtain ⟨W,t⟩ := ev
    cases h : W.a
    · rw [W.unique hh C h] at t
      rw [ind_oneP t]
      exact (ind_le_one _).trans (le_add_of_nonneg_left (ind_nonneg _))
    rw [W.unique hh B h] at t
    rw [ind_oneP t]
    exact (ind_le_one _).trans (le_add_of_nonneg_right (ind_nonneg _))
  linarith only [bound,arm_upper reg hh top no B,arm_upper reg hh top no C]

theorem high_arms (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (high : 1/4 < tripleRate D j) (p : Bool) :
    D.Represented (remRow D j M p) ∧
     (twice D (remRow D j M p) ∨ twice D (remRow D j M (!p))) := by
  constructor
  · by_contra bad
    linarith only [high,rate_sum top p,no_rate bad,rate_double reg hh top no (!p)]
  by_contra! bad
  linarith only [high,rate_sum top p,single_bound reg hh top no bad.1,
    single_bound reg hh top no bad.2]

theorem equal_overlap (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (same : D.height (remRow D j M p) = D.height (remRow D j M (!p)))
    (B : Arm D j M p) (C : Arm D j M (!p)) :
    1/128 ≤ D.chargeMean j (fun x s => ind (takes B x s ∧ takes C x s)) := by
  have eq := D.inj ((arm_height reg hh B).trans (same.trans (arm_height reg hh C).symm))
  have diff := diff_bottom reg hh top no B C eq
  have opp : D.Top (D.ht C.u) (remRow D j M p + D.mark M) := by
    rw [rem_flip];exact arm_top C
  have c' : D.ht C.t < D.ht B.u := eq.symm ▸ C.lt
  have h := ticket_overlap reg hh top B.lt c' (arm_lt top B) diff
    (arm_indep reg hh top no B) (arm_top B) opp (congrArg D.ht eq).le p B.a B.b (!p) C.a C.b
  have move (x : Mask A) (s : J → Bool) :
      takes C x s ↔ ticket D (remRow D j M p) M B.u C.t (!p) C.a C.b x s := by
    unfold takes ticket
    rw [eq]
    by_cases z : x (D.mark M) = 0
    · have hit : x (remRow D j M (!p)) = x (remRow D j M p) := by
        rw [←rem_flip,map_add,z,add_zero]
      rw [hit]
    simp [z]
  simp only [move]
  exact h

theorem equal_rate (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (same : D.height (remRow D j M p) = D.height (remRow D j M (!p)))
    (high : 1/4 < tripleRate D j) : tripleRate D j ≤ 5/16 := by
  obtain ⟨u,c,a,b,lt,eq⟩ := (high_arms reg hh top no high p).1
  obtain ⟨v,f,d,e,lv,h⟩ := (high_arms reg hh top no high (!p)).1
  let B : Arm D j M p := ⟨u,c,a,b,lt,eq⟩
  let C : Arm D j M (!p) := ⟨v,f,d,e,lv,h⟩
  have bound : 4 * D.chargeMean j
      (fun x s => ind (panel D j M p x s ∨ panel D j M (!p) x s)) +
      4 * D.chargeMean j (fun x s => ind (takes B x s ∧ takes C x s)) ≤
      rate D j M p + rate D j M (!p) := by
    unfold rate
    rw [←mul_add,←mul_add,←D.charge_add,←D.charge_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply D.charge_mono
    intro x s
    have both := ind_imp (P:=takes B x s ∧ takes C x s)
      (Q:=panel D j M p x s ∧ panel D j M (!p) x s)
      (fun t => ⟨⟨B,t.1⟩,⟨C,t.2⟩⟩)
    apply (add_le_add_right both _).trans
    by_cases l : panel D j M p x s <;> by_cases r : panel D j M (!p) x s <;>
      norm_num [ind,l,r]
  have lo := equal_overlap reg hh top no same B C
  have rev : D.height (remRow D j M (!p)) ≤ D.height (remRow D j M (!(!p))) := by
    rw [Bool.not_not];exact same.ge
  by_cases twice' : twice D (remRow D j M p)
  · have not' := fun t => no_both_double reg hh top no same twice' t
    linarith only [bound,lo,rate_union top p,side_fits reg hh top no same.le,
      single_bound reg hh top no not']
  linarith only [bound,lo,rate_union top p,side_fits reg hh top no rev,
    single_bound reg hh top no twice']

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.equal_rate
