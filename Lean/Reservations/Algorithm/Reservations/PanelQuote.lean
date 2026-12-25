import Reservations.PanelMeans

/-!
# First-comparison base prices under the actual sampling law

Use affine functions of the two table entries. This keeps the four
active outcomes, the two possible retained A slots, and the absent slots
in one formula, even for a negative coefficient on a retained slot.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 950000

structure Bill where
  fixed : ℝ
  left : ℝ
  right : ℝ

def Bill.evaluate (a : Bill) (x y : ℝ) := a.fixed + a.left * x + a.right * y

def quote (L : Layout) (g : Data → Bill) (o : Readout) :=
  (g (encode o).1).evaluate
    (padding2 (entryFee L false o)/(16*(unit : ℝ)))
    (padding2 (entryFee L true o)/(16*(unit : ℝ)))

theorem charge_exact (L : Layout) (g : Data → Bill) (u : Data) :
    ∑ k ∈ Checked.keys (table L) u, (Signed.Table.multiplicity (number L) k : ℝ) *
        quote L g (decode ⟨u,k⟩) =
      (g u).evaluate (scaledTotal L u false) (scaledTotal L u true) *
      (assignmentCount (number L) : ℝ) := by
  let n : ℝ := assignmentCount (number L)
  have hn : n ≠ 0 := by
    unfold n assignmentCount
    split_ifs <;> norm_num
  have h0 : ∑ k ∈ Checked.keys (table L) u, (Signed.Table.multiplicity (number L) k : ℝ) =
      n := by unfold n; exact_mod_cast (actual_checked L).keys_paid u
  have h1 (k : ℕ) :
      (Signed.Table.multiplicity (number L) k : ℝ) * quote L g (decode ⟨u,k⟩) =
      (Signed.Table.multiplicity (number L) k : ℝ) * (g u).fixed +
      (g u).left * ((Signed.Table.multiplicity (number L) k : ℝ) *
        padding2 (entryFee L false (decode ⟨u,k⟩))) / (16*(unit:ℝ)) +
      (g u).right * ((Signed.Table.multiplicity (number L) k : ℝ) *
        padding2 (entryFee L true (decode ⟨u,k⟩))) / (16*(unit:ℝ)) := by
    simp only [quote,Bill.evaluate,encode,decode]
    ring
  simp only [h1,sum_add_distrib,← sum_mul,← sum_div,← mul_sum,h0,total_exact]
  unfold scaledTotal Bill.evaluate
  have hu : (unit : ℝ) ≠ 0 := by norm_num [unit]
  unfold n at hn ⊢
  field_simp

theorem quote_mean (L : Layout) (g : Data → Bill) :
    average L (quote L g) =
    (∑ u, (g u).evaluate (scaledTotal L u false) (scaledTotal L u true))/8 := by
  have hn : (assignmentCount (number L) : ℝ) ≠ 0 := by
    unfold assignmentCount
    split_ifs <;> norm_num
  unfold average
  rw [sum_congr rfl (fun u _ => charge_exact L g u),← sum_mul,mul_div_mul_right _ _ hn]

def markBill (u : Data) : Bill :=
  if u.2.1 = 1 then ⟨1/2,0,0⟩ else ⟨3/5,-1/5,-1/5⟩

def slotBill (r good : Bool) (u : Data) : Bill :=
  if u.2.1 = 1 then
    if decide (u.1 = 1) = r ∧ good then ⟨4/5,-1/5,0⟩ else ⟨1/2,0,0⟩
  else if u.1 = 1 then ⟨1/2,0,0⟩
  else if r then (if u.2.2 then ⟨1/5,0,1/5⟩ else ⟨4/5,0,-1/5⟩)
       else if u.2.2 then ⟨4/5,-1/5,0⟩ else ⟨1/5,1/5,0⟩

theorem data_sum (g : Data → ℝ) :
    ∑ u, g u = g (0,0,false) + g (0,0,true) + g (0,1,false) + g (0,1,true) +
       g (1,0,false) + g (1,0,true) + g (1,1,false) + g (1,1,true) := by
  rw [← Equiv.sum_comp (Equiv.prodCongr boolField (Equiv.prodCongr boolField (Equiv.refl Bool))) g]
  simp [Fintype.sum_prod_type,boolField]
  ring

theorem mark_base (L : Layout) :
    average L (quote L markBill) = 11/20 - ((averages L).own : ℝ)/10 := by
  rw [quote_mean,data_sum,(match_averages L).own]
  simp [markBill,Bill.evaluate,activeOwn]
  ring

theorem a_same (L : Layout) (b : F) :
    scaledTotal L (b,1,true) false = scaledTotal L (b,1,false) false := by
  simp [scaled_extract,state,rightBit]

def Aprice (m : Means) (r good : Bool) : ℝ :=
  if good then (if r then m.rightA else m.leftA : Rat) else 3/2

def difference (m : Means) (r : Bool) : ℝ :=
  if r then m.diff₁ else m.diff₀

theorem slot_base (L : Layout) (r good : Bool) :
    average L (quote L (slotBill r good)) =
    23/40 - Aprice (averages L) r good/20 + difference (averages L) r/40 := by
  rw [quote_mean,data_sum]
  cases r <;> cases good <;>
    simp [slotBill,Bill.evaluate,Aprice,difference,(match_averages L).leftA,
      (match_averages L).rightA,(match_averages L).diff₀,(match_averages L).diff₁,a_same] <;> ring

end Reservations.Selection
#print axioms Reservations.Selection.slot_base
#print axioms Reservations.Selection.mark_base
