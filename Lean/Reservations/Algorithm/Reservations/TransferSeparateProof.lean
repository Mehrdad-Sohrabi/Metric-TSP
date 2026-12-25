import Reservations.TransferSeparateTestc
import Reservations.TransferSeparateTestb3100
import Reservations.TransferSeparateTestb3101
import Reservations.TransferSeparateTestb3111
import Reservations.TransferSeparateTestb3300
import Reservations.TransferSeparateTestb3301
import Reservations.TransferSeparateTestb3310
import Reservations.TransferSeparateTestb3311
import Reservations.TransferSeparateAtoms
import Reservations.PaperSeparateRates
import Reservations.PaperSeparateDouble
import Reservations.PaperSeparateSingle
import Reservations.PaperZeroSeparate

/-!
# All distinct-top donors with a represented higher endpoint

The eight exact tests are paired with the sign and row calculations
and evaluated against the actual clipped entries of the signed tables.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k M : J} {q : D.SinglePair j} {a : A}


theorem accepted (g : Group) (c f h k w t : F) :
    test g (recipe g) c f h k w t = true := by
  cases g
  · exact test_c _ _ _ _ _ _
  · exact test_b3100 _ _ _ _ _ _
  · exact test_b3101 _ _ _ _ _ _
  · exact test_b3111 _ _ _ _ _ _
  · exact test_b3300 _ _ _ _ _ _
  · exact test_b3301 _ _ _ _ _ _
  · exact test_b3310 _ _ _ _ _ _
  · exact test_b3311 _ _ _ _ _ _

theorem cost_le (G : Group) (m : Mode) (R : Rows F) (al : aligned m R = true) :
    cost R (recipe G) ≤ sixteen G.rate m R := by
  obtain ⟨c,f,h,k,w,t⟩ := R
  have p := accepted G c f h k w t
  simp only [test,Bool.and_eq_true] at p
  have ok : bet ⟨c,f,h,k,w,t⟩ G (recipe G) m = true := by
    cases m
    · exact p.1.1
    · exact p.1.2
    · exact p.2
  simpa only [bet,al,Bool.not_true,Bool.false_or,decide_eq_true_eq] using ok

variable [Fintype J] {Z : D.Family} {P : OwnerPlan Z} {a : Tickets D}
theorem income_floor (g : Frame q) (U : Window q) (r : D.Doubled g.L) (G : Group) :
    1/16 ≤ U.mu (g.income r G.rate) := by
  rw [g.sum_income]
  have e : 2048 ≤ U.mu (fun x _ => (sixteen G.rate (g.mode r) ((g.rows r).bits x) : ℝ)) := by
    refine (weighted g r U (recipe G) (recipe_allowed G)).trans (U.mono ?_)
    intro x s _
    exact_mod_cast cost_le G (g.mode r) ((g.rows r).bits x) (g.sync r U.hh x)
  linarith only [e]

theorem double_paid (g : Frame q) (U : Window q) (gd : Good g P) (r : D.Doubled g.L)
    (hz : Z g.L = .double r) : 1/2 ≤ U.mu (original q P) := by
  let G := group (Profile.double r).code U.z (decide ((!g.l) = r.zero))
  have capped := table_rate (Profile.double r).code U.z (decide ((!g.l) = r.zero)) (code_double r)
  refine le_trans ?_ (g.lower_double U gd r hz G.rate capped)
  exact le_trans (show (1:ℝ)/2 ≤ 7/16 + 1/16 by norm_num)
    (add_le_add le_rfl (income_floor g U r G))

theorem paid (g : Frame q) (U : Window q) (gd : Good g P)
    (hfr : FullRegimeNeed P) (ha : AssignedSingletons P) (ht : TicketNeed P a) :
    1/2 ≤ U.mu (original q P) := by
  cases hz : Z g.L with
  | empty no => exact unrepresented g U gd hfr ha ht no
  | single p => exact single_paid g U gd p hz
  | double r => exact double_paid g U gd r hz


end Reservations.Selection.System.Transfer.Separate

#print axioms Reservations.Selection.System.Transfer.Separate.paid
