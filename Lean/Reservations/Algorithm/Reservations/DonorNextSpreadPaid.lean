import Reservations.DonorNextSpreadOne
import Reservations.DonorNextSpreadTwo

/-! # §13. Sharper tariff for the covered singleton at a low paired double -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighSpread
open SharedBits
variable (adj : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q) (t : q.i = i) (hi : high p)
include reg hh adj e hp hq t hi

theorem covered_price {M : J → Menu (A:=A)} (w : SheetsRich Z raw M)
    (pick : Pick Z p (raw j)) (rep : D.Represented (row p))
    (col : EmptyRow.col p = false)
    (m : ((M j).pick (D.value i b)).side.port ∈ checkedColumns.ports false)
    (r : ((M j).pick (D.value i b)).side.port.role = .Q)
    (c : ((M j).pick (D.value i b)).side.port.cat = 5)
    (count : ((M j).pick (D.value i b)).side.port.reps = if twice D (row p) then 2 else 1) :
    1024 + ticks D (covered Z p k i b) ≤
      (both Absent.p11 ((M j).pick (D.value i b)).side.port:ℝ) := by
  have mark := (edge reg hh adj p q e).flip.owner hh t
  rw [t] at mark
  let Q := ((M j).pick (D.value i b)).side.port
  have use {n : ℕ} (nn : 1024 ≤ n) (a : DoubleSheet.Rate p (M j) n) :
      ((if twice D (row p) then 1136 else 1152):ℝ) + n ≤ 2 * (both Absent.p11 Q:ℝ) := by
    have y := a (b:=b) mark ⟨k,e⟩
    rw [col] at y
    obtain ⟨u,v⟩ := transfer m r c nn y
    rw [count] at u v
    unfold both Q
    rw [min_def]
    by_cases tw : twice D (row p) <;> simp [tw] at u v ⊢ <;> split_ifs <;>
      first | exact_mod_cast u | exact_mod_cast v
  have z := half (b:=b) reg hh adj hp hq t
  change _ ≤ (both Absent.p11 Q:ℝ)
  by_cases tw : twice D (row p)
  · have a := use (by unfold HighDouble.tariff;split <;> decide) ((w p hp rep).high_rate hi tw)
    rw [ite_eq_left tw,HighDouble.tariff] at a
    have h := SpreadTwo.price reg hh adj hp hq t e hi tw pick
    linarith only [a,h,z]
  obtain ⟨B,f,fit,fee,_⟩ := ((w p hp rep).higherOne hi tw).2
  have a := use (by cases f <;> decide +kernel) fee
  rw [ite_eq_right tw] at a
  have h := SpreadOne.segment_price reg hh B adj hp hq t e hi tw f fit
  linarith only [a,h,z]
end HighSpread

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighSpread.covered_price
