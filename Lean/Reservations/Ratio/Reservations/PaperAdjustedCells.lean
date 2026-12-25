import Reservations.PaperUpperMarked

/-!
# A uniform version of the two quartile estimates

A slight undercount of the base cells gives a common threshold for
all layout codes. The adjusted mean is at least 7/32 on B and 1/4
on the type-one C panel. In a subsequent lemma the conditional
orientation average is bounded by 1/2 at every fixed mask, so any
event of mask mass 1/4 adds 1/8 or 1/16 directly.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1900000

def smallCell (L : Layout) (c : Cell) (t : Bool) : Int :=
  let v := clipZ (c.neg t)
  if v ≤ 50 ∨ (number L = 100 ∧ c.key = 15) then 0
  else if number L / 10 = 32 ∧ c.key ∈ [5561,6551,5661,6651,5161,6151] then
    min 25000000000 v
  else v

def smallPay (L : Layout) (o : Readout) : ℝ :=
  (smallCell L (retrieve L o) (rightBit (encode o).1) : ℝ) / 50000000000

theorem small_le (L : Layout) (o : Readout) : smallPay L o ≤ tableSource L o := by
  unfold smallPay tableSource negEntry
  rw [clip_real]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  norm_cast
  dsimp only [smallCell]
  split_ifs
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact min_le_right _ _
  exact le_rfl

def smallMass (L : Layout) (st : ℕ) (t : Bool) : Int :=
  ((entries L st t).map fun (c : Cell) =>
    (Signed.Table.multiplicity (number L) c.key : Int) * smallCell L c t).sum

theorem small_B (L : Layout) (hl : number L ≠ 0) (t : Bool) :
    7 * 50000000000 * (assignmentCount (number L) : Int) ≤ 32 * smallMass L 1 t := by
  cases L <;> first | exact (hl rfl).elim | cases t <;> decide +kernel

theorem small_C (L : Layout) (hl : number L = 100) (t : Bool) :
    1 * 50000000000 * (assignmentCount (number L) : Int) ≤ 4 * smallMass L 2 t := by
  cases L <;> first | exact (absurd hl (by decide)) | cases t <;> decide +kernel

theorem avgSmall (L : Layout) (u : Data) (st : ℕ) (t : Bool)
    (ht : Reservations.Selection.table L u = entries L st t) (hr : rightBit u = t) :
    average L (fun o => if (encode o).1 = u then smallPay L o else 0) =
      (smallMass L st t : ℝ) / 50000000000 / (8 * (assignmentCount (number L) : ℝ)) := by
  rw [average_at_data]
  congr 1
  have h := keys_cells L u (fun c => (smallCell L c (rightBit u) : ℝ) / 50000000000)
  refine h.trans ?_
  rw [ht, hr]
  unfold smallMass
  rw [Int.cast_list_sum, List.map_map, list_sum_div]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply]
  push_cast
  ring

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

theorem small_mean (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct)
    (u : Data) (st : ℕ) (t : Bool) (ht : Reservations.Selection.table p.code u = entries p.code st t)
    (hr : rightBit u = t) {num den : Int} (hd : 0 < den)
    (bound : num * 50000000000 * (assignmentCount (number p.code) : Int) ≤
      den * smallMass p.code st t) :
    (num : ℝ) / den ≤
      8 * D.mean (fun x s => if p.addr x s = u then smallPay p.code (p.read x s) else 0) := by
  have h := p.average_price reg hh (fun o => if (encode o).1 = u then smallPay p.code o else 0)
  change _ ≤ 8 * D.mean (fun x s =>
    (fun o => if (encode o).1 = u then smallPay p.code o else 0) (p.read x s))
  rw [h, avgSmall p.code u st t ht hr]
  have hc : (0:ℝ) < (assignmentCount (number p.code) : ℝ) := by
    unfold assignmentCount
    split_ifs <;> norm_num
  have ht' : (num:ℝ) * 50000000000 * (assignmentCount (number p.code) : ℝ) ≤
      (den:ℝ) * (smallMass p.code st t : ℝ) := by exact_mod_cast bound
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  field_simp
  linarith only [ht']

theorem small_meanC (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct)
    (hL : number p.code = 100) (t : Bool) :
    (1:ℝ)/4 ≤ 8 * D.mean (fun x s =>
      if p.addr x s = ((0:F), (0:F), t) then smallPay p.code (p.read x s) else 0) := by
  simpa using small_mean p reg hh ((0:F), (0:F), t) 2 t (table_C _ t)
    (by simp [rightBit]) (by norm_num) (small_C _ hL t)

theorem small_meanB (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct)
    (hL : number p.code ≠ 0) (t : Bool) :
    (7:ℝ)/32 ≤ 8 * D.mean (fun x s =>
      if p.addr x s = ((1:F), (0:F), t) then smallPay p.code (p.read x s) else 0) := by
  simpa using small_mean p reg hh ((1:F), (0:F), t) 1 t (table_B _ t)
    (by simp [rightBit]) (by norm_num) (small_B _ hL t)

end Reservations.Selection.System.Transfer
