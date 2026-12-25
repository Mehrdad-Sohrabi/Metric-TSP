import Reservations.OwnerStatements

/-!
# From the slot sources to the table entries

Manuscript §"Recovering the surplus at the lower slots" (Draft 7470–7475): "otherwise take the
negative base excess divided by `E`, adding `g` at type 1. Cap at one." A donor slot `(i,b)` that
is active (`x (mark i) = 0`) and negative (`s i ≠ b`) has booked value equal to the negative entry
of its own retrieved table cell (`booked_neg`, layouts below `330`), and floor charge `-d`. Hence
its source `slotSourceF` is at least the *table source*
`min(1, (neg entry + d)/E)` of its own panel readout (`slotSourceF_ge_table`), as long as the
statement floor added at an active owner is nonnegative; on the type-one key-33 panel the source
is one. This is the quantity averaged by the donor checks of `verify_transfer.py`
(`DonorPanelEstimates`), there written `min(E, base + d)/E`.

`src_ge_table` passes to the plan's sources, minimised over the designation of `l`, when the
donor's readout does not see `l`.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- The negative own entry of the cell retrieved for a readout, in units of one. -/
def negEntry (L : Layout) (o : Readout) : ℝ :=
  ((retrieve L o).neg (rightBit (encode o).1) : ℝ) / (unit : ℝ)

/-- The table source of a readout: the negative entry above `-d`, divided by `E`, capped at one. -/
def tableSource (L : Layout) (o : Readout) : ℝ :=
  min 1 (max 0 (negEntry L o + 1/6) / (5/6))

theorem tableSource_range (L : Layout) (o : Readout) :
    0 ≤ tableSource L o ∧ tableSource L o ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) (by norm_num)), min_le_left _ _⟩

section Link
variable [Fintype J] (Z : D.Family)

/-- At an active negative slot the booked value is the negative entry of the own cell. -/
theorem booked_neg {i : J} {b : Bool} {x : Mask A} {s : J → Bool}
    (act : x (D.mark i) = 0) (hn : s i ≠ b) (low : number (Z i).code < 330) :
    booked Z i b x s = negEntry (Z i).code ((Z i).read x s) := by
  have h := (Z i).nominal Z b s act low
  simp only [hn, ite_false] at h
  exact h

/-- At an active negative slot the slot floor is the negative entry plus `d` plus the floor. -/
theorem slotFloorF_eq (fl : J → Bool → Draw J A) {i : J} {b : Bool} {x : Mask A}
    {s : J → Bool} (act : x (D.mark i) = 0) (hn : s i ≠ b) (low : number (Z i).code < 330) :
    slotFloorF Z fl i b x s = negEntry (Z i).code ((Z i).read x s) + 1/6 + fl i b x s := by
  unfold slotFloorF
  rw [booked_neg Z act hn low, active_floor act, ite_eq_left act]
  ring

/-- The slot source of an active negative slot is at least its table source, if the floor
there is nonnegative off the type-one key-33 panel (where the source is one). -/
theorem slotSourceF_ge_table (fl : J → Bool → Draw J A) {i : J} {b : Bool} {x : Mask A}
    {s : J → Bool} (act : x (D.mark i) = 0) (hn : s i ≠ b) (low : number (Z i).code < 330)
    (hfl : ¬ (number (Z i).code = 100 ∧ ((Z i).item x s).key = 33) → 0 ≤ fl i b x s) :
    tableSource (Z i).code ((Z i).read x s) ≤ slotSourceF Z fl i b x s := by
  unfold slotSourceF
  rw [ite_eq_right hn]
  split_ifs with h33
  · exact (tableSource_range _ _).2
  · have hfl' : 0 ≤ fl i b x s := hfl (fun h => h33 ⟨act, h.1, h.2⟩)
    unfold tableSource
    rw [slotFloorF_eq Z fl act hn low]
    apply min_le_min_left
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact max_le_max le_rfl (by linarith)

/-- On the type-one key-33 panel the slot source of an active negative slot is one. -/
theorem slotSourceF_key33 (fl : J → Bool → Draw J A) {i : J} {b : Bool} {x : Mask A}
    {s : J → Bool} (act : x (D.mark i) = 0) (hn : s i ≠ b) (one : number (Z i).code = 100)
    (key : ((Z i).item x s).key = 33) : slotSourceF Z fl i b x s = 1 := by
  unfold slotSourceF
  rw [ite_eq_right hn, ite_eq_left ⟨act, one, key⟩]

/-- The plan's sources: if the donor's readout and its mark bit do not see the designation of
`l ≠ i`, the minimised source is still at least the table source. -/
theorem src_ge_table (w : OwnerPlan Z) {l i : J} {b : Bool} {x : Mask A} {s : J → Bool}
    (hl : l ≠ i) (act : x (D.mark i) = 0) (hn : s i ≠ b) (low : number (Z i).code < 330)
    (blind : (Z i).read x (flip l s) = (Z i).read x s)
    (hfl : ¬ (number (Z i).code = 100 ∧ ((Z i).item x s).key = 33) → 0 ≤ w.floor i b x s)
    (hfl' : ¬ (number (Z i).code = 100 ∧ ((Z i).item x (flip l s)).key = 33) →
      0 ≤ w.floor i b x (flip l s)) :
    tableSource (Z i).code ((Z i).read x s) ≤ w.src l i b x s := by
  have hn' : flip l s i ≠ b := by
    simp only [flip, ite_eq_right hl.symm]
    exact hn
  have h₁ := slotSourceF_ge_table Z w.floor act hn low hfl
  have h₂ := slotSourceF_ge_table Z w.floor act hn' low hfl'
  rw [blind] at h₂
  exact le_min h₁ h₂

end Link
end Reservations.Selection.System
