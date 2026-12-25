import Reservations.IsoTodayConsistent

/-!
# §13, lower bound for each compatible seven-bit mask

A consistent word on m binary rows has probability at least 2^(-m).
In the character expansion every term has nonnegative expectation.
The zero character contributes one, with no independence requirement
on the observed rows.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V R : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem probability [Fintype R] (reg : D.Coordinates) (r : R → A) (target : R → F)
    (low : ∀ n, D.Below D.n (r n))
    (valid : ∀ v, combination r v = 0 → form v target = 0) :
    1 ≤ (Fintype.card (R → F) : ℝ) * D.E 0 (fun x => ind (observe r x = target)) := by
  have aux (x : Mask A) :
      (Fintype.card (R → F) : ℝ) * ind (observe r x = target) =
      ∑ u, char (combination r u) x * phase (form u target) := by
    simp only [←char_form,orthogonal,ind,mul_ite,mul_one,mul_zero]
  rw [← D.E_mul,funext aux]
  rw [D.E_sum 0 univ (fun u x => char (combination r u) x * phase (form u target))]
  have nn (u : R → F) : 0 ≤ D.E 0 (fun x => char (combination r u) x * phase (form u target)) := by
    by_cases h : combination r u = 0
    · simp [h,valid u h,char,phase,D.E_const]
    have bound : D.Below D.n (combination r u) := by
      intro k hk
      simp [combination,map_sum,map_smul,fun n => low n k hk]
    have eq : D.E 0 (char (combination r u)) = 0 := D.fair_nonzero reg bound h
    rw [D.E_mul',eq,zero_mul]
  have unit : D.E 0 (fun x => char (combination r 0) x * phase (form 0 target)) = 1 := by
    simp [char,form,phase,D.E_const]
  exact unit.symm.le.trans (single_le_sum (fun u _ => nn u) (mem_univ _))

variable [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}

def test (B : LowerPair q) (i : J) (b : Bool) (x : Mask A) :=
  observe (displayed B i b) x = aim

theorem probability_test [Fintype I] (reg : D.Coordinates) (hh : D.Distinct)
    (B C : LowerPair q) (bd : Boundary q y i b)
    {l : I → V × V} (hg : Represents l D.raw univ)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (w : W q = D.value i (!b))
    (u : C.u = B.u) (bit : C.a = !B.a) :
    1/128 ≤ D.E 0 (fun x => ind (test B i b x)) := by
  have h := probability reg (displayed B i b) aim (displayed_low B i b)
    (consistent hh B C bd hg top w u bit)
  norm_num [Fintype.card_fun,F,ZMod.card] at h
  unfold test
  linarith only [h]

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.probability_test
