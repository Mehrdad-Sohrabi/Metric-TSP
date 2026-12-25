import Reservations.TransferCells
import Reservations.TransferSourceCases

/-!
# Scalar cost of a live edge at an unrepresented marked vertex
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1150000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i M : J} {b : Bool}

theorem mass_witness (p : 0 < mass Z j k i b) : ∃ x s, live Z j k i b x s := by
  by_contra h
  push Not at h
  simp [mass,ind,h,D.mean_const] at p

theorem mass_link (p : 0 < mass Z j k i b) :
    level D k = level D j ∧ D.mark j = D.mark k + D.value i b := by
  obtain ⟨x,s,h⟩ := mass_witness p
  exact ⟨h.1,h.2.1.2.2.1⟩

theorem mass_off (h : ¬incident D j) : mass Z j k i b = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (mass_nn _ _ _ _ _)
  intro p
  obtain ⟨tie,e⟩ := mass_link p
  exact h ⟨k,tie.symm,i,b,cancel_left e⟩

theorem mass_phase (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (j k i : J) (b C d : Bool) :
    D.stageMean j d C false (fun x s => ind (live Z j k i b x s)) = mass Z j k i b := by
  have f : (fun x s => ind (live Z j k i b x s)) =
      fun x s => ind (own D k x = true) * ind (live Z j k i b x s) +
        ind (own D k x = false) * ind (live Z j k i b x s) := by
    funext x s
    cases own D k x <;> simp [ind]
  rw [f,D.stage_add,peer_stage reg hh,peer_stage reg hh]
  ring

theorem mass_three (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    {j k i M : J} (b : Bool) (top : D.Top (D.ht M) (D.mark j))
    (no : ¬D.Represented (D.mark j)) : 32 * mass Z j k i b ≤ 3 := by
  by_cases pos : 0 < mass Z j k i b
  swap
  · linarith only [pos]
  obtain ⟨tie,e⟩ := mass_link pos
  have lo := (shared_below reg hh e tie).trans (top_le reg hh j)
  have test : mass Z j k i b ≤ 3/32 := by
    rw [← mass_phase reg hh _ _ _ _ _ true true]
    refine le_trans (D.stage_mono _ _ _ _ ?_) (quiet_mass reg hh top lo b true true)
    intro x s
    by_cases a : live Z j k i b x s
    · have n : ¬full D j x := fun h => a.2.2.1 (.inr (.inl ⟨no_code no,.inl h⟩))
      exact le_of_eq ((ind_oneP a).trans (ind_oneP (And.intro n a.2.1.2.2.2)).symm)
    rw [ind_zeroP a]
    exact ind_nonneg _
  linarith only [test]

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.mass_three
