import Reservations.ZeroTodayRebate

/-!
# §13. From the actual pair and triple tests to the contact discount

The four hypotheses below are events, not frequency estimates. They
are obtained by projecting a live edge onto its endpoints.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData.Rebate
open Finset Parity LocalBits Classical Signed.Table Isolated
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y i M : J} {p b : Bool} {q : D.SinglePair j}
    {x : Mask A} {s : J → Bool}

theorem subevent (bd : Boundary q y i b) (hp : ¬D.pairedChild j)
    {E : Mask A → (J → Bool) → Prop}
    (h : ∀ x s, E x s → D.PairEventAt x s j y i b ∧ ¬ (Profile.single q).protectedAt x s ∧
      ¬ (x (D.mark y) = 0 ∧ ∃ M c, D.Top (D.ht M) (D.mark y) ∧
      x (D.mark y + D.value M c) = 0 ∧ x (D.mark M) = 0) ∧ ¬D.TripleEvent x s y) :
    64 * D.mean (fun x s => ind (E x s)) ≤ 32 * amount q i b := by
  rw [amount,←mul_assoc,show (32:ℝ)*2=64 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 64)
  apply D.mean_mono
  intro x s
  apply ind_imp
  intro hit
  obtain ⟨pair,unpay,quiet,no⟩ := h x s hit
  have ev := eligible_of_pair bd hp pair unpay quiet
  by_cases ne : q.i = i
  swap
  · exact ruled_out bd ne ev no
  subst i
  refine ⟨ev,?_⟩
  rintro ⟨mk,mi⟩
  have hi : x (D.value q.i q.b) = 0 := by
    by_cases same : q.b = b
    · rw [same,ev.2.2.1]
    have opp : q.b = !b := by cases b <;> cases d : q.b <;> simp_all
    rw [opp,←D.mark_partner,map_add,mi,ev.2.2.1,zero_add]
  exact ev.2.2.2.2.1 ⟨(slot_equal q ev).trans hi,mk⟩

theorem obstruction (reg : D.Coordinates) (hh : D.Distinct) (bd : Boundary q y i b)
    (tag : q.k = M) (high : 9/4 < 32 * amount q i b) :
    q.i ≠ i ∧ ∃ s t, D.mark M + D.value q.i (!q.b) = D.plane i b s t := by
  have ne : q.i ≠ i := by
    intro h
    subst i
    exact high.not_ge (same_reduced reg hh q b)
  refine ⟨ne,?_⟩
  by_contra! no
  apply high.not_ge
  apply paid reg hh bd.earlier ne
  rw [W_eq,tag]
  exact no

theorem side_label (bd : Boundary q y i b) (tag : q.k = M) (side : q.c = p) :
    D.mark y + D.value M p = D.value q.i q.b + D.value i b := by
  rw [←cancelR bd.link,q.pair,tag,side,add_right_comm,add_assoc (D.value q.i q.b),double_zero,add_zero]

theorem upper_distinct {j' : J} {q' : D.SinglePair j'} (hh : D.Distinct) (ne : j ≠ j')
    (tag : q.k = M) (side : q.c = p) (tag' : q'.k = M) (side' : q'.c = p) :
    D.value q.i q.b ≠ D.value q'.i q'.b := by
  intro eq
  apply ne
  apply hh.inj
  rw [q.pair,q'.pair,tag,side,tag',side',eq]

end Reservations.Selection.System.Transfer.ZeroData.Rebate
#print axioms Reservations.Selection.System.Transfer.ZeroData.Rebate.subevent
#print axioms Reservations.Selection.System.Transfer.ZeroData.Rebate.obstruction
