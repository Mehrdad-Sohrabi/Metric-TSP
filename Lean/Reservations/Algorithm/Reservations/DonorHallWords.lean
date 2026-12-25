import Reservations.DonorWordTable
import Reservations.PrimaryLocalWords
import Reservations.TransferPathChart

/-!
# §13: applying both numerical columns to the represented flow

A local assignment gives all twelve bounds requested by
`FixedShares.Words`. It suffices to identify the endpoint records
and bound each adjacent pair. There is no separate hypothesis on
the sum of contributions along a path.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall DonorTickets
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {c : Room J}

theorem fits_maximum (b : Bool) (k t : ℕ) :
    (Score.limit b k t:ℝ) ≤ (maximum k t:ℝ) := by
  rw [Nat.cast_le]
  unfold Score.limit
  split
  all_goals first | exact Nat.zero_le _ | decide

def edgeCount (Z : D.Family) (i j : J) := ∑ e, demand Z i j e

def stateCost (c : Room J) (i : J) (a : ℕ) :=
  2112 * (a:ℝ) - available (c i false) (c i true) a

abbrev Assignment (Z : D.Family) (c : Room J) :=
  Score.Assign Score.actual (Adj Z) (edgeCount Z) (stateCost c)

theorem edgeCount_symm (Z : D.Family) (i j : J) :
    edgeCount Z j i = edgeCount Z i j := by
  simp only [edgeCount,demand_symm Z j i]

theorem edge_value (Z : D.Family) (w : J → ℕ) (i j : J) :
    edge Z w i j = (w i:ℝ) * w j * edgeCount Z i j / 2 := by
  unfold edge line edgeCount
  ring

theorem words_of_assignment (nn : ∀ j C, 0 ≤ c j C) (X : Assignment Z c) : Words Z c where
  nn := nn
  two := by
    intro w hw a b ab ha hb
    simp only [edge_value]
    exact (X.two (fun e => e.symm) ab ⟨ha,hw a⟩ ⟨hb,hw b⟩).trans (fits_maximum ..)
  three := by
    intro w hw a b d ab bd ad ha hb hd
    simp only [edge_value]
    exact (X.three (fun e => e.symm) ab bd ad ⟨ha,hw a⟩ ⟨hb,hw b⟩ ⟨hd,hw d⟩).trans
      (fits_maximum ..)
  four := by
    intro w hw a b d e ab bd de ad be ha hb hd he
    simp only [edge_value]
    exact (X.four (fun e => e.symm) ab bd de ad be (edgeCount_symm Z d e)
      ⟨ha,hw a⟩ ⟨hb,hw b⟩ ⟨hd,hw d⟩ ⟨he,hw e⟩).trans (fits_maximum ..)

end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.words_of_assignment
