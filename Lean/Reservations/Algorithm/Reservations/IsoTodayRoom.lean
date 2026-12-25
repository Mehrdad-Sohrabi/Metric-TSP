import Reservations.IsoTodayShift
/-!
# §13, using surplus in the path capacities

The fixed fee vanishes on represented paths. There the entire
difference between nominal and actual primary cost is available
to the path flow. Away from paths the first-flow argument still
uses this difference for the partner singleton.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical TwoFlows
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ} {c : PathHall.Room J}

structure Available (Z : D.Family) (raw : J → ℕ) (c : PathHall.Room J) : Prop where
  path : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    representedPath D j →
    let p := firstCount q (raw j)
    primaryCount Z j ≤ p → rho q ≤ allowance q p →
    ∀ C, c j C ≤ price q p C - primaryCount Z j
  away : ∀ j, ¬representedPath D j → ∀ C, c j C ≤ 0

theorem variable_bills (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (T : ZeroData Z) (R : (reset Z raw T).routeData.Route)
    (covered : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
      primaryCount Z j ≤ localCount Z raw j)
    (ad : owners Z raw) (room : Available Z raw c) :
    bills ((reset Z raw T).fixed R) c raw := by
  intro j q hz hp inc p C
  let T' := reset Z raw T
  by_cases path : representedPath D j
  · have one : number (Z j).code = 100 := by rw [hz,code_single q hp]
    have pn : primaryCount Z j ≤ (p:ℝ) := (covered j q hz hp).trans_eq
      (congrArg Nat.cast (local_single raw q hz))
    have bound := T'.overhead_bound R reg hh ex c one C
      (by norm_num) (ZeroData.ordinary reg hh one)
    rw [T'.path j (ZeroData.represented_one one) path,mul_zero] at bound
    rw [←FixedShares.fixed_cost _ c]
    exact (add_le_add_left bound _).trans
      (by rw [zero_add]; exact room.path j q hz hp path pn ((ad j q hz hp inc).1 path) C)
  have old := adjusted_bills reg hh ex T R covered ad j q hz hp inc C
  exact (add_le_add_right ((room.away j path C).trans (TwoFlows.nonnegative Z raw j C)) _).trans old

theorem flexible (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (T : ZeroData Z) (loc : T.Local) (hall : T.Test)
    (covered : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
      primaryCount Z j ≤ localCount Z raw j)
    (ad : owners Z raw) (room : Available Z raw c)
    (path : PathHall.Fits (FixedShares.demand Z) c) :
    ∃ M : StateTable Z, Solvency M raw := by
  let T' := reset Z raw T
  obtain ⟨R⟩ := T'.routeData.route (T'.fits hall)
  exact finance (T'.fixed R) c (T'.zero_paid R reg hh loc)
    (variable_bills reg hh ex T R covered ad room) path

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.flexible
