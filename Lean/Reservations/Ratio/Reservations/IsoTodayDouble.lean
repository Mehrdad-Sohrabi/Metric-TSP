import Reservations.IsoTodayLimits
import Reservations.IsoTodayShift
import Reservations.IsoTodayHigh
import Reservations.TransferLongOff
/-!
# §13, all high double cases at an isolated type-one owner
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical TwoFlows
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} {q : D.SinglePair j} {n : ℕ}
    (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q) (hp : ¬D.pairedChild j)
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
include reg hh hz hp hg

theorem high_double (tw : twice D (row q)) (eq : D.height (D.mark q.k) = D.ht q.i)
    (tall : UpperPanel.HighTally Z q n) (pay : paid Z q n) : adjusted Z q n := by
  have risk := rho_double q tw eq.ge
  by_cases yes : D.Represented (D.mark q.k)
  · have grid : n ≤ 1984 ∨ n = 2016 := by
      have b := tall.grid
      omega
    have short : n = 2016 → shortUpper q := fun bad =>
      Classical.byContradiction fun long => long_off reg hh q tall.exceptional eq yes long bad
    have allow := TwoFlows.high_720 q tw eq yes grid short
    simp only [adjusted,firstCount,ite_eq_left tw.repr]
    refine ⟨fun _ => by linarith only [risk,allow],fun _ =>
      ⟨by linarith only [risk,allow],.inr ?_⟩⟩
    exact represented reg hh hz hp hg tw eq yes allow (pay hp tw eq yes)
  have pn : primaryCount Z j ≤ firstCount q n := by
    rw [firstCount,ite_eq_left tw.repr]
    exact (remaining_upper reg hh q hz hp tw.repr).trans tall.count
  apply ordinary_pass _ pn
  by_cases lower : D.Represented (D.mark q.i)
  · exact high_ordinary q tw eq yes lower tall.grid
  exact smaller_pass q risk tw.repr (TwoFlows.high_640 q tw eq yes lower tall.cap)
    (by norm_num) (fun _ => unrepresented reg hh hz hp hg tw eq yes lower)

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.high_double
