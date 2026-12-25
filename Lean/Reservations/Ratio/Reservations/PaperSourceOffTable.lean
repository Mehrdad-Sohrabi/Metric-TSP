import Reservations.PaperSourcePair

/-!
# The type-three B table with an inactive first witness

Retain exactly the entries whose leading digit is 1 or 2.
The restricted sum has mean at least 1/16 before conditioning on
that witness bit. For layouts 320 and 321 it is at least 7/64.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000

def off_amount (t : Bool) (c : Cell) : Int :=
  if c.key < 3000 then clipZ (c.neg t) else 0

def off_sum (L : Layout) (t : Bool) : Int :=
  ((entries L 1 t).map fun (c : Cell) =>
    (Signed.Table.multiplicity (number L) c.key : Int) * off_amount t c).sum

def off_target (L : Layout) : ℕ :=
  if number L = 320 ∨ number L = 321 then 7 else 4

theorem off_check (L : Layout) (hL : 300 ≤ number L) (t : Bool) :
    (off_target L : Int) * 50000000000 * (assignmentCount (number L) : Int) ≤
      64 * off_sum L t := by
  cases L <;> cases t <;> first | exact (absurd hL (by decide)) | decide +kernel

def off_read (L : Layout) (o : Readout) : ℝ :=
  if o.key < 3000 then tableSource L o else 0

theorem off_read_decode (L : Layout) (u : Data) (k : ℕ) :
    off_read L (decode ⟨u,k⟩) =
      (off_amount (rightBit u) (lookup (Reservations.Selection.table L u) k) : ℝ) / 50000000000 := by
  unfold off_read off_amount
  rw [lookup_key,tableSource_decode]
  change (if k < 3000 then _ else _) = _
  by_cases h : k < 3000 <;> simp [h]

theorem average_off (L : Layout) (t : Bool) :
    average L (fun o => if (encode o).1 = ((1:F), (0:F), t) then off_read L o else 0) =
      (off_sum L t : ℝ) / 50000000000 / (8 * (assignmentCount (number L) : ℝ)) := by
  rw [average_at_data]
  congr 1
  let u : Data := ((1:F),(0:F),t)
  have h := keys_cells L u (fun c => (off_amount (rightBit u) c : ℝ) / 50000000000)
  simp only [off_read_decode]
  have hr : rightBit u = t := by simp [u,rightBit]
  have ht : Reservations.Selection.table L u = entries L 1 t := table_B L t
  rw [h,ht,hr]
  unfold off_sum
  rw [Int.cast_list_sum,List.map_map,list_sum_div]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply]
  push_cast
  ring

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {i : J}

theorem off_mean (reg : D.Regular) (hh : D.Distinct) (p : D.Doubled i) (b : Bool) :
    (off_target (Profile.double p).code : ℝ)/64 ≤
      D.stageMean i b false false (fun x s =>
        off_read (Profile.double p).code ((Profile.double p).read x s)) := by
  let P := Profile.double p
  let t := P.zero != b
  have sum := P.average_price reg hh (fun o =>
    if (encode o).1 = ((1:F),(0:F),t) then off_read P.code o else 0)
  have eq (x : Mask A) (s : J → Bool) :
      D.stage i b false false x s * off_read P.code (P.read x s) =
      (if (encode (P.read x s)).1 = ((1:F),(0:F),t) then off_read P.code (P.read x s) else 0) := by
    rw [stage_addr P b false]
    change (if P.addr x s = ((1:F),(0:F),t) then (1:ℝ) else 0) * _ =
      (if P.addr x s = ((1:F),(0:F),t) then _ else _)
    split <;> simp
  change (off_target P.code : ℝ)/64 ≤
      8 * D.mean (fun x s => D.stage i b false false x s * off_read P.code (P.read x s))
  rw [funext fun x => funext (eq x),sum,average_off]
  have checked : (off_target P.code : ℝ) * 50000000000 * (assignmentCount (number P.code) : ℝ) ≤
      64 * (off_sum P.code t : ℝ) := by exact_mod_cast off_check P.code (code_double p) t
  have hc : (0:ℝ) < (assignmentCount (number P.code) : ℝ) := by
    unfold assignmentCount
    split_ifs <;> norm_num
  field_simp
  linarith only [checked]

end Reservations.Selection.System.Transfer
