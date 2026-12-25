import Reservations.ReadCapacity

/-!
# Exact capacity after reimbursing the negative slot

The type-one bound allows a full unit on every panel. The two type-three
layouts with a type-one parent use the reserved mass for keys 3343 and
4333. All arithmetic in the certificate is rational.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1200000

def holdback (l : ℕ) : Rat :=
  if l < 200 then Signed.E else if l/10 = 31 then Signed.E/64 else 0

def exactNeg (l : ℕ) (x y : PanelTotals) (r : Bool) : Rat :=
  ((if r then y.right else x.left : Int):Rat)/(16*(unit:Rat)*assignmentCount l)

def roomC (l : ℕ) (x y : PanelTotals) : Rat :=
  let k := l/100
  let n : Rat := assignmentCount l
  if k == 0 then Signed.E/2 else if k == 1 then
    Signed.E*(14/16-(2112+1339+448+256+400)/Signed.N) else
    min (3/2 - exactNeg l x y false - Signed.E*(x.reserved:Rat)/n)
        (3/2 - exactNeg l x y true - Signed.E*(y.reserved:Rat)/n)

theorem roomC_upper (L : Signed.Layout) :
    (Rates.ofLayout L).room ≤ roomC (number L) (extract L 2 false) (extract L 2 true) := by
  simp only [Rates.ofLayout,Rates.data,roomC,averages,means]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact min_le_right _ _

def sufficient (l : ℕ) (x y : PanelTotals) (r : Bool) :=
  roomC l x y + holdback l + exactNeg l x y r ≤ 3/2

theorem sufficient_all (L : Signed.Layout) (r : Bool) :
    sufficient (number L) (extract L 2 false) (extract L 2 true) r := by
  cases L with
  | l000 =>
    change sufficient 0 (totals 0 2 false rows000c0) (totals 0 2 true rows000c1) r
    rw [check000c0.2,check000c1.2]
    unfold sufficient
    cases r <;> decide +kernel
  | l100 =>
    change sufficient 100 (totals 100 2 false rows100c0) (totals 100 2 true rows100c1) r
    rw [check100c0.2,check100c1.2]
    unfold sufficient
    cases r <;> decide +kernel
  | l200 =>
    change sufficient 200 (totals 200 2 false rows200c0) (totals 200 2 true rows200c1) r
    rw [check200c0.2,check200c1.2]
    unfold sufficient
    cases r <;> decide +kernel
  | l310 =>
    change sufficient 310 (totals 310 2 false rows310c0) (totals 310 2 true rows310c1) r
    rw [check310c0.2,check310c1.2]
    unfold sufficient
    cases r <;> decide +kernel
  | l311 =>
    change sufficient 311 (totals 311 2 false rows311c0) (totals 311 2 true rows311c1) r
    rw [check311c0.2,check311c1.2]
    unfold sufficient
    cases r <;> decide +kernel
  | l320 =>
    change sufficient 320 (totals 320 2 false rows320c0) (totals 320 2 true rows320c1) r
    rw [check320c0.2,check320c1.2]
    unfold sufficient
    cases r <;> decide +kernel
  | l321 =>
    change sufficient 321 (totals 321 2 false rows321c0) (totals 321 2 true rows321c1) r
    rw [check321c0.2,check321c1.2]
    unfold sufficient
    cases r <;> decide +kernel
  | l330 =>
    change sufficient 330 (totals 330 2 false rows330c0) (totals 330 2 true rows330c1) r
    rw [check330c0.2,check330c1.2]
    unfold sufficient
    cases r <;> decide +kernel
  | l331 =>
    change sufficient 331 (totals 331 2 false rows331c0) (totals 331 2 true rows331c1) r
    rw [check331c0.2,check331c1.2]
    unfold sufficient
    cases r <;> decide +kernel

theorem real_reserve (L : Signed.Layout) (r : Bool) :
    ((Rates.ofLayout L).room:ℝ) + (holdback (number L):ℝ) + scaledTotal L (0,0,r) r ≤ 3/2 := by
  have h : (Rates.ofLayout L).room + holdback (number L) +
      exactNeg (number L) (extract L 2 false) (extract L 2 true) r ≤ 3/2 :=
    le_trans (add_le_add (add_le_add (roomC_upper L) le_rfl) le_rfl) (sufficient_all L r)
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at hr
  rw [scaled_extract]
  simp only [state,rightBit,zero_ne_one,ite_false,slotValue]
  cases r <;> simpa only [Bool.false_eq_true,ite_false,ite_true,exactNeg,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_intCast,
    Rat.cast_natCast] using hr

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

theorem room_from_increment (Z : D.Family) (w : J → Bool → ℝ) (j : J) (b : Bool)
    (reg : D.Regular) (hh : D.Distinct) (f : Payments J A)
    (h : D.stageMean j b true false (fun x s => f j b x s - reference Z w j b x s) ≤
      (holdback (number (Z j).code):ℝ)) :
    ((Z j).rates.room:ℝ) ≤ D.free f j b := by
  rw [D.stage_sub,stage_ref Z w j b reg hh] at h
  rw [D.close_stage,D.stage_sub,D.stage_const_neg hh reg]
  unfold Profile.rates
  linarith only [h,real_reserve (Z j).code ((Z j).zero ^^ b)]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.room_from_increment
