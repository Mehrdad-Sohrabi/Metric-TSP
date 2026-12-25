import Reservations.PrimaryLocalAccepted

/-!
# Realized counts for high residuals with two representations

The density comparison uses owner activity and excludes the two
funded triple events before evaluating the five-sign tally.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel
open Finset Parity Classical LocalBits
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (P : ResidualPair D (row q)) (lt : D.ht P.k < D.ht q.i)
    (reg : D.Regular) (hh : D.Distinct) (rest : D.ChildRestriction)
    (hz : Z j = .single q) {cert special cut : Bool}

theorem remaining_pre : remainingCount Z q ≤ preCount Z q := by
  unfold remainingCount
  split
  · exact sub_le_self _ (by unfold thirdSaving; split <;> norm_num)
  exact min_le_left _ _

include lt hh rest hz in
theorem census (G : Gate P cert special cut) :
    remainingCount Z q ≤ 16384 * 2 * D.mean (model P cert special cut) := by
  refine remaining_pre.trans ?_
  rw [preCount,chargeMean,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  have nn : 0 ≤ model P cert special cut x s := by
    unfold model
    split_ifs <;> positivity
  by_cases act : x (D.mark j) = 0
  swap
  · simpa [miss,ind,act] using nn
  by_cases ev : preliminary Z q x s
  swap
  · simpa [miss,ind,ev] using nn
  have ha : x (D.value q.i q.b) = x (row q) := by
    rw [row,map_add,active_test Z q ev,zero_add]
  have hp : x (D.value q.k q.c) = x (row q) := by
    have eq := act
    rw [q.pair,map_add] at eq
    rw [←ha,←cancel_left eq.symm,zero_add]
  rw [model_of hp ha (accepted_event hh rest lt G hz ev hp ha)]
  simp [miss,ind,ev,act]

include lt reg hh rest hz
theorem census_free (fr : D.Fresh (adjoin (D.mark q.i) P.rows)) :
    remainingCount Z q ≤ 1984 := by
  rw [← frequency_free P lt reg hh fr]
  exact census P lt hh rest hz ⟨by simp,by simp,by simp,fun _ => rfl⟩

theorem census_known (t : Shape) (eq : D.mark q.i = value P t)
    (own : t = .fu → ∃ y, D.mark y = row q) :
    remainingCount Z q ≤ (t.raw : ℝ) := by
  have G : Gate P t.cert (t == .fu) true := by
    refine ⟨fun ok => certified P lt hh t ok eq,?_,fun h => own (beq_iff_eq.mp h),fun _ => rfl⟩
    intro h
    rw [beq_iff_eq.mp h] at eq
    exact eq.trans (add_comm _ _)
  rw [←t.check,←frequency P lt reg hh t eq]
  exact census P lt hh rest hz G

theorem census_unowned (eq : D.mark q.i = value P .fu) (no : ¬∃ y, D.mark y = row q) :
    remainingCount Z q ≤ 1120 := by
  have G : Gate P true false false :=
    ⟨fun _ => certified P lt hh .fu rfl eq,by simp,by simp,fun y => (no y).elim⟩
  have h := census P lt hh rest hz G
  rw [frequency P lt reg hh .fu eq,Shape.unowned] at h
  norm_num at h
  exact h

#print axioms census_known
#print axioms census_unowned
end Reservations.Selection.System.Transfer.UpperPanel
