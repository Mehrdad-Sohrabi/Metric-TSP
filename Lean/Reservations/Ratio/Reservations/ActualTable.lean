import Reservations.PanelMass
import Reservations.HistoryChain

/-!
# The actual checked panels under uniform sampling

All fifty-four checked lists are supplied by the manuscript's certificate
module. The expectation identities apply to any scalar use of the key.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1200000

def number : Layout → ℕ
  | .l000 => 0
  | .l100 => 100
  | .l200 => 200
  | .l310 => 310
  | .l311 => 311
  | .l320 => 320
  | .l321 => 321
  | .l330 => 330
  | .l331 => 331

def pickLists (a b c d e f : List Cell) (i : ℕ) (s : Bool) :=
  if i = 0 then (if s then b else a) else if i = 1 then (if s then d else c)
  else if s then f else e

def entries : Layout → ℕ → Bool → List Cell
  | .l000 => pickLists rows000a0 rows000a1 rows000b0 rows000b1 rows000c0 rows000c1
  | .l100 => pickLists rows100a0 rows100a1 rows100b0 rows100b1 rows100c0 rows100c1
  | .l200 => pickLists rows200a0 rows200a1 rows200b0 rows200b1 rows200c0 rows200c1
  | .l310 => pickLists rows310a0 rows310a1 rows310b0 rows310b1 rows310c0 rows310c1
  | .l311 => pickLists rows311a0 rows311a1 rows311b0 rows311b1 rows311c0 rows311c1
  | .l320 => pickLists rows320a0 rows320a1 rows320b0 rows320b1 rows320c0 rows320c1
  | .l321 => pickLists rows321a0 rows321a1 rows321b0 rows321b1 rows321c0 rows321c1
  | .l330 => pickLists rows330a0 rows330a1 rows330b0 rows330b1 rows330c0 rows330c1
  | .l331 => pickLists rows331a0 rows331a1 rows331b0 rows331b1 rows331c0 rows331c1

def table (L : Layout) (u : Data) := entries L (state u) (rightBit u)

theorem checked_entries (L : Layout) (i : ℕ) (s : Bool) (hi : i ≤ 2) :
    validPanel (number L) i s (entries L i s) = true := by
  cases L with
  | l000 =>
    interval_cases i <;> cases s
    · exact check000a0.1
    · exact check000a1.1
    · exact check000b0.1
    · exact check000b1.1
    · exact check000c0.1
    · exact check000c1.1
  | l100 =>
    interval_cases i <;> cases s
    · exact check100a0.1
    · exact check100a1.1
    · exact check100b0.1
    · exact check100b1.1
    · exact check100c0.1
    · exact check100c1.1
  | l200 =>
    interval_cases i <;> cases s
    · exact check200a0.1
    · exact check200a1.1
    · exact check200b0.1
    · exact check200b1.1
    · exact check200c0.1
    · exact check200c1.1
  | l310 =>
    interval_cases i <;> cases s
    · exact check310a0.1
    · exact check310a1.1
    · exact check310b0.1
    · exact check310b1.1
    · exact check310c0.1
    · exact check310c1.1
  | l311 =>
    interval_cases i <;> cases s
    · exact check311a0.1
    · exact check311a1.1
    · exact check311b0.1
    · exact check311b1.1
    · exact check311c0.1
    · exact check311c1.1
  | l320 =>
    interval_cases i <;> cases s
    · exact check320a0.1
    · exact check320a1.1
    · exact check320b0.1
    · exact check320b1.1
    · exact check320c0.1
    · exact check320c1.1
  | l321 =>
    interval_cases i <;> cases s
    · exact check321a0.1
    · exact check321a1.1
    · exact check321b0.1
    · exact check321b1.1
    · exact check321c0.1
    · exact check321c1.1
  | l330 =>
    interval_cases i <;> cases s
    · exact check330a0.1
    · exact check330a1.1
    · exact check330b0.1
    · exact check330b1.1
    · exact check330c0.1
    · exact check330c1.1
  | l331 =>
    interval_cases i <;> cases s
    · exact check331a0.1
    · exact check331a1.1
    · exact check331b0.1
    · exact check331b1.1
    · exact check331c0.1
    · exact check331c1.1

theorem actual_checked (L : Layout) : Checked (number L) (table L) := by
  refine ⟨fun u => checked_entries _ _ _ ?_⟩
  unfold state
  split_ifs <;> decide

def average (L : Layout) (g : Readout → ℝ) :=
  (∑ u : Data, ∑ k ∈ Checked.keys (table L) u,
    (Signed.Table.multiplicity (number L) k : ℝ) * g (decode ⟨u,k⟩)) /
    (8 * (assignmentCount (number L) : ℝ))

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}

theorem tally_prod {R U : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]
    (g : (R → F) → (U → Bool) → ℝ) :
    tally g = ∑ t : (R → F) × (U → Bool), g t.1 t.2 := by
  rw [Fintype.sum_prod_type]
  exact tally_equiv g (Equiv.refl (R → F)) (Equiv.refl (U → Bool))

theorem single_tally (L : Layout) (g : Readout → ℝ)
    (lo : 0 < number L) (hi : number L < 300) :
    tally (fun w s => g (singleRead w s))/256 = average L g := by
  unfold average
  rw [← (single_model lo hi).weighted (actual_checked L) g]
  have hz : 8*(assignmentCount (number L) : ℝ) = 256 := by
    norm_num [assignmentCount,lo.ne',hi]
  rw [hz,tally_prod]
  rfl

theorem double_tally (L : Layout) (g : Readout → ℝ)
    (hi : 300 ≤ number L) :
    tally (fun w s => g (doubleRead w s))/1024 = average L g := by
  unfold average
  rw [← (double_model hi).weighted (actual_checked L) g]
  have hz : 8*(assignmentCount (number L) : ℝ) = 1024 := by
    have hn : number L ≠ 0 := by omega
    norm_num [assignmentCount,hn,hi.not_gt]
  rw [hz,tally_prod]
  rfl

def emptyData : ((Fin 2 → F) × (Fin 1 → Bool)) ≃ Data where
  toFun v := (v.1 0,v.1 1,v.2 0)
  invFun u := (![u.1,u.2.1],fun _ => u.2.2)
  left_inv v := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i
      rfl
  right_inv _ := rfl

theorem zero_tally (g : Readout → ℝ) :
    tally (fun w s => g (emptyRead w s))/8 = average .l000 g := by
  unfold average
  have h := zero_model.weighted (T := table .l000) (actual_checked .l000) g
  rw [show number .l000 = 0 from rfl,← h]
  have hz : 8*(assignmentCount 0 : ℝ) = 8 := by norm_num [assignmentCount]
  rw [hz,tally_prod,← Equiv.sum_comp emptyData]
  rfl

theorem Profile.average_price [Fintype J] (p : D.Profile j) (reg : D.Regular)
    (hh : D.Distinct) (g : Readout → ℝ) :
    D.mean (fun x s => g (p.read x s)) = average p.code g := by
  rw [p.mean_price reg hh]
  cases p with
  | empty _ => exact zero_tally g
  | single h =>
    apply single_tally
    · simp only [code]; split <;> decide
    · simp only [code]; split <;> decide
  | double h =>
    apply double_tally
    simp only [code,doubleCode]
    split_ifs <;> decide

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.Profile.average_price
