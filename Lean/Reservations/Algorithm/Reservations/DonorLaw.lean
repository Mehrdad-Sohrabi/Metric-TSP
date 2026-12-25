import Reservations.SourceLink
import Reservations.DonorPanelEstimates

/-!
# The own-panel law of an unrestricted donor, against the kernel-checked tables

For a donor in own state C (respectively B) with orientation `t`, its table source
(`tableSource`, `SourceLink.lean`) has conditional mean equal to the multiplicity-weighted sum of
the clipped negative entries of the checked list `entries L 2 t` (`entries L 1 t`), divided by
`E` and the assignment count (`Profile.condMean_tableSource`). The kernel checks that this sum
equals the raw-panel sum of the ported donor check (`cellClip_samples…`, the same numbers as
`verify_transfer.py`'s `avg(layout,0,·)`), and that it gives the unrestricted means of the
manuscript (Draft 7589–7603): at least `1/4` in own C at type 1 and `3/8` at types 2 and 3
(`adaptive_donor_checks`), and at least `7/32` in own B at every represented type (`check_B`).

`Profile.unrestricted_C` and `Profile.unrestricted_B` state these as conditional means under the
uniform mask and coins, for the donor's own readout (no other conditioning). The joint law with an
owner's event is the next step (fresh pivots).
-/

noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-- `min(E, max(0, v + d))` in table units. -/
def clipZ (v : Int) : Int := min 50000000000 (max 0 (v + 10000000000))

/-- The multiplicity-weighted sum of the clipped negative entries of a checked list. -/
def cellClipSum (L : Layout) (st : ℕ) (t : Bool) : Int :=
  ((entries L st t).map fun (c : Cell) => (Signed.Table.multiplicity (number L) c.key : Int) * clipZ (c.neg t)).sum

/-- Both orientations reach the rational bound `num/den` on the conditional mean. -/
def boundOK (L : Layout) (st : ℕ) (num den : Int) : Bool :=
  [false, true].all fun t =>
    num * 50000000000 * (assignmentCount (number L) : Int) ≤ den * cellClipSum L st t

theorem cellClip_samples_100c :
    cellClipSum .l100 2 false = DonorPanels.total DonorPanels.S100c0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l100 2 true = DonorPanels.total DonorPanels.S100c1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_100b :
    cellClipSum .l100 1 false = DonorPanels.total DonorPanels.S100b0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l100 1 true = DonorPanels.total DonorPanels.S100b1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_200c :
    cellClipSum .l200 2 false = DonorPanels.total DonorPanels.S200c0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l200 2 true = DonorPanels.total DonorPanels.S200c1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_200b :
    cellClipSum .l200 1 false = DonorPanels.total DonorPanels.S200b0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l200 1 true = DonorPanels.total DonorPanels.S200b1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_310c :
    cellClipSum .l310 2 false = DonorPanels.total DonorPanels.S310c0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l310 2 true = DonorPanels.total DonorPanels.S310c1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_310b :
    cellClipSum .l310 1 false = DonorPanels.total DonorPanels.S310b0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l310 1 true = DonorPanels.total DonorPanels.S310b1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_311c :
    cellClipSum .l311 2 false = DonorPanels.total DonorPanels.S311c0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l311 2 true = DonorPanels.total DonorPanels.S311c1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_311b :
    cellClipSum .l311 1 false = DonorPanels.total DonorPanels.S311b0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l311 1 true = DonorPanels.total DonorPanels.S311b1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_320c :
    cellClipSum .l320 2 false = DonorPanels.total DonorPanels.S320c0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l320 2 true = DonorPanels.total DonorPanels.S320c1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_320b :
    cellClipSum .l320 1 false = DonorPanels.total DonorPanels.S320b0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l320 1 true = DonorPanels.total DonorPanels.S320b1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_321c :
    cellClipSum .l321 2 false = DonorPanels.total DonorPanels.S321c0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l321 2 true = DonorPanels.total DonorPanels.S321c1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_321b :
    cellClipSum .l321 1 false = DonorPanels.total DonorPanels.S321b0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l321 1 true = DonorPanels.total DonorPanels.S321b1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_330c :
    cellClipSum .l330 2 false = DonorPanels.total DonorPanels.S330c0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l330 2 true = DonorPanels.total DonorPanels.S330c1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_330b :
    cellClipSum .l330 1 false = DonorPanels.total DonorPanels.S330b0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l330 1 true = DonorPanels.total DonorPanels.S330b1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_331c :
    cellClipSum .l331 2 false = DonorPanels.total DonorPanels.S331c0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l331 2 true = DonorPanels.total DonorPanels.S331c1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem cellClip_samples_331b :
    cellClipSum .l331 1 false = DonorPanels.total DonorPanels.S331b0 (fun e => DonorPanels.clip e.2.2) ∧
    cellClipSum .l331 1 true = DonorPanels.total DonorPanels.S331b1 (fun e => DonorPanels.clip e.2.2) := by
  decide +kernel

theorem boundC_100 : boundOK .l100 2 1 4 = true := by decide +kernel
theorem boundB_100 : boundOK .l100 1 7 32 = true := by decide +kernel
theorem boundC_200 : boundOK .l200 2 3 8 = true := by decide +kernel
theorem boundB_200 : boundOK .l200 1 7 32 = true := by decide +kernel
theorem boundC_310 : boundOK .l310 2 3 8 = true := by decide +kernel
theorem boundB_310 : boundOK .l310 1 7 32 = true := by decide +kernel
theorem boundC_311 : boundOK .l311 2 3 8 = true := by decide +kernel
theorem boundB_311 : boundOK .l311 1 7 32 = true := by decide +kernel
theorem boundC_320 : boundOK .l320 2 3 8 = true := by decide +kernel
theorem boundB_320 : boundOK .l320 1 7 32 = true := by decide +kernel
theorem boundC_321 : boundOK .l321 2 3 8 = true := by decide +kernel
theorem boundB_321 : boundOK .l321 1 7 32 = true := by decide +kernel
theorem boundC_330 : boundOK .l330 2 3 8 = true := by decide +kernel
theorem boundB_330 : boundOK .l330 1 7 32 = true := by decide +kernel
theorem boundC_331 : boundOK .l331 2 3 8 = true := by decide +kernel
theorem boundB_331 : boundOK .l331 1 7 32 = true := by decide +kernel

/-- The clipped table source in table units. -/
theorem clip_real (n : Int) :
    min 1 (max 0 ((n : ℝ) / (unit : ℝ) + 1/6) / (5/6)) = (clipZ n : ℝ) / 50000000000 := by
  unfold clipZ
  push_cast
  norm_num [unit]
  rcases le_total ((n:ℝ) + 10000000000) 0 with h | h
  · rw [max_eq_left (by linarith : (n:ℝ)/60000000000 + 1/6 ≤ 0), max_eq_left h]
    norm_num
  · rw [max_eq_right (by linarith : (0:ℝ) ≤ (n:ℝ)/60000000000 + 1/6), max_eq_right h]
    rcases le_total ((n:ℝ) + 10000000000) 50000000000 with h' | h'
    · rw [min_eq_right (by linarith : ((n:ℝ)/60000000000 + 1/6)/(5/6) ≤ 1), min_eq_right h']
      ring
    · rw [min_eq_left (by linarith : (1:ℝ) ≤ ((n:ℝ)/60000000000 + 1/6)/(5/6)), min_eq_left h']
      norm_num

/-- Averaging a function supported on one own datum `u`. -/
theorem average_at_data (L : Layout) (u : Data) (g : Readout → ℝ) :
    average L (fun o => if (encode o).1 = u then g o else 0) =
      (∑ k ∈ Checked.keys (table L) u, (Signed.Table.multiplicity (number L) k : ℝ) * g (decode ⟨u,k⟩)) /
        (8 * (assignmentCount (number L) : ℝ)) := by
  unfold average
  rw [sum_eq_single u]
  · simp only [decode, encode, ite_true]
  · intro b _ ne
    apply sum_eq_zero
    intro k _
    simp [decode, encode, ne]
  · simp

/-- The key sum over a checked list is the cell sum with multiplicities. -/
theorem keys_cells (L : Layout) (u : Data) (f : Cell → ℝ) :
    ∑ k ∈ Checked.keys (table L) u, (Signed.Table.multiplicity (number L) k : ℝ) * f (lookup (table L u) k) =
      ((table L u).map fun (c : Cell) => (Signed.Table.multiplicity (number L) c.key : ℝ) * f c).sum := by
  rw [Checked.keys, List.sum_toFinset _ ((actual_checked L).key_uniq _), List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp_apply, lookup_mem (actual_checked L) u hc]

/-- The table source at a decoded address. -/
theorem tableSource_decode (L : Layout) (u : Data) (k : ℕ) :
    System.tableSource L (decode ⟨u,k⟩) =
      (clipZ ((lookup (table L u) k).neg (rightBit u)) : ℝ) / 50000000000 := by
  unfold System.tableSource System.negEntry retrieve
  rw [← clip_real]
  rfl

theorem table_C (L : Layout) (t : Bool) : table L ((0:F), (0:F), t) = entries L 2 t := by
  simp [table, state, rightBit]

theorem table_B (L : Layout) (t : Bool) : table L ((1:F), (0:F), t) = entries L 1 t := by
  simp [table, state, rightBit]

theorem list_sum_div (xs : List Cell) (f : Cell → ℝ) (c : ℝ) :
    (xs.map f).sum / c = (xs.map (fun x => f x / c)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [add_div, ih]

/-- The conditional sum at own datum `u` of the table source, through `cellClipSum`. -/
theorem average_tableSource (L : Layout) (u : Data) (st : ℕ) (t : Bool)
    (ht : table L u = entries L st t) (hr : rightBit u = t) :
    average L (fun o => if (encode o).1 = u then System.tableSource L o else 0) =
      (cellClipSum L st t : ℝ) / 50000000000 / (8 * (assignmentCount (number L) : ℝ)) := by
  rw [average_at_data]
  congr 1
  have h := keys_cells L u (fun c => (clipZ (c.neg (rightBit u)) : ℝ) / 50000000000)
  simp only [tableSource_decode]
  rw [h, ht, hr]
  unfold cellClipSum
  rw [Int.cast_list_sum, List.map_map, list_sum_div]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply]
  push_cast
  ring


/-- The bound of `boundOK` on the conditional mean, in real form. -/
theorem boundOK_real {L : Layout} {st : ℕ} {num den : Int} (hd : 0 < den)
    (h : boundOK L st num den = true) (t : Bool) :
    (num : ℝ) / den ≤ (cellClipSum L st t : ℝ) / 50000000000 / (assignmentCount (number L) : ℝ) := by
  have hc : (0:ℝ) < (assignmentCount (number L) : ℝ) := by
    unfold assignmentCount
    split_ifs <;> norm_num
  simp only [boundOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have ht : num * 50000000000 * (assignmentCount (number L) : Int) ≤ den * cellClipSum L st t := by
    cases t
    · exact h.1
    · exact h.2
  have ht' : (num:ℝ) * 50000000000 * (assignmentCount (number L) : ℝ) ≤
      (den:ℝ) * (cellClipSum L st t : ℝ) := by exact_mod_cast ht
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  rw [div_div, div_le_div_iff₀ hd' (by positivity)]
  nlinarith [ht']

/-- The unrestricted own-C mean of the manuscript: `1/4` at type 1, `3/8` at types 2 and 3. -/
def lowC (L : Layout) : ℝ := if number L = 100 then 1/4 else 3/8

theorem cellC_bound (L : Layout) (hL : number L ≠ 0) (t : Bool) :
    lowC L ≤ (cellClipSum L 2 t : ℝ) / 50000000000 / (assignmentCount (number L) : ℝ) := by
  cases L
  · exact absurd rfl hL
  · have h := boundOK_real (by norm_num) boundC_100 t
    norm_num [lowC, number] at h ⊢
    linarith
  · have h := boundOK_real (by norm_num) boundC_200 t
    norm_num [lowC, number] at h ⊢
    linarith
  · have h := boundOK_real (by norm_num) boundC_310 t
    norm_num [lowC, number] at h ⊢
    linarith
  · have h := boundOK_real (by norm_num) boundC_311 t
    norm_num [lowC, number] at h ⊢
    linarith
  · have h := boundOK_real (by norm_num) boundC_320 t
    norm_num [lowC, number] at h ⊢
    linarith
  · have h := boundOK_real (by norm_num) boundC_321 t
    norm_num [lowC, number] at h ⊢
    linarith
  · have h := boundOK_real (by norm_num) boundC_330 t
    norm_num [lowC, number] at h ⊢
    linarith
  · have h := boundOK_real (by norm_num) boundC_331 t
    norm_num [lowC, number] at h ⊢
    linarith

theorem cellB_bound (L : Layout) (hL : number L ≠ 0) (t : Bool) :
    (7:ℝ)/32 ≤ (cellClipSum L 1 t : ℝ) / 50000000000 / (assignmentCount (number L) : ℝ) := by
  cases L
  · exact absurd rfl hL
  · exact boundOK_real (by norm_num) boundB_100 t
  · exact boundOK_real (by norm_num) boundB_200 t
  · exact boundOK_real (by norm_num) boundB_310 t
  · exact boundOK_real (by norm_num) boundB_311 t
  · exact boundOK_real (by norm_num) boundB_320 t
  · exact boundOK_real (by norm_num) boundB_321 t
  · exact boundOK_real (by norm_num) boundB_330 t
  · exact boundOK_real (by norm_num) boundB_331 t

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J] {j : J}

/-- The conditional mean of the table source at a fixed own datum, as a cell sum. -/
theorem Profile.condMean_tableSource (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct)
    (u : Data) (st : ℕ) (t : Bool) (ht : table p.code u = entries p.code st t)
    (hr : rightBit u = t) :
    8 * D.mean (fun x s => if p.addr x s = u then System.tableSource p.code (p.read x s) else 0) =
      (cellClipSum p.code st t : ℝ) / 50000000000 / (assignmentCount (number p.code) : ℝ) := by
  have h := p.average_price reg hh (fun o => if (encode o).1 = u then System.tableSource p.code o else 0)
  have e : (fun x s => if p.addr x s = u then System.tableSource p.code (p.read x s) else 0) =
      (fun x s => (fun o => if (encode o).1 = u then System.tableSource p.code o else 0) (p.read x s)) :=
    rfl
  rw [e, h, average_tableSource p.code u st t ht hr]
  have hc : (0:ℝ) < (assignmentCount (number p.code) : ℝ) := by
    unfold assignmentCount
    split_ifs <;> norm_num
  field_simp

/-- Unrestricted C donors (Draft 7589–7599): in own state C with orientation `t`, the table
source has conditional mean at least `1/4` at type 1 and `3/8` at types 2 and 3. -/
theorem Profile.unrestricted_C (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct)
    (hL : number p.code ≠ 0) (t : Bool) :
    lowC p.code ≤ 8 * D.mean (fun x s =>
      if p.addr x s = ((0:F), (0:F), t) then System.tableSource p.code (p.read x s) else 0) := by
  rw [p.condMean_tableSource reg hh _ 2 t (table_C _ t) (by simp [rightBit])]
  exact cellC_bound _ hL t

/-- Unrestricted B donors (Draft 7602–7603): in own state B with orientation `t`, the table
source has conditional mean at least `7/32` at every represented type. -/
theorem Profile.unrestricted_B (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct)
    (hL : number p.code ≠ 0) (t : Bool) :
    (7:ℝ)/32 ≤ 8 * D.mean (fun x s =>
      if p.addr x s = ((1:F), (0:F), t) then System.tableSource p.code (p.read x s) else 0) := by
  rw [p.condMean_tableSource reg hh _ 1 t (table_B _ t) (by simp [rightBit])]
  exact cellB_bound _ hL t

end System
end Reservations.Selection

