import Reservations.DonorAdvanceTally

/-! # §13. Primary, complete and ordinary counts on every attainable low double layout -/
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity UpperPanel
set_option maxHeartbeats 45000000
set_option maxRecDepth 24000

/-- A row for the low double catalogue. The first upper slot belongs
to the distinguished side in all asymmetric records. -/
inductive Style
  | independent | flat | markedHF | markedHFK | markedCHF
  | slotHK | slotHF | slotHFK | oppositeHK | oppositeHF
  deriving DecidableEq

def Layout.style : Layout → Style
  | .independent => .independent
  | .marked .hk | .marked .chfk | .one .hfk true | .one .chk true => .flat
  | .marked .hf | .marked .ck => .markedHF
  | .marked .hfk | .marked .chk => .markedHFK
  | .marked .chf | .marked .cfk => .markedCHF
  | .one .hk false => .slotHK
  | .one .hf false | .one .ck false => .slotHF
  | .one .hfk false | .one .chk false => .slotHFK
  | .one .hk true => .oppositeHK
  | .one .hf true | .one .ck true => .oppositeHF

def Layout.reversed : Layout → Bool
  | .marked .ck | .marked .chk | .marked .cfk | .one .ck _ | .one .chk _ => true
  | _ => false

def Style.cap : Style → ℕ
  | .independent => 1648
  | .flat | .oppositeHF => 1664
  | .markedHF | .slotHFK => 1568
  | .markedHFK | .slotHF => 1696
  | .markedCHF => 1536
  | .slotHK => 1760
  | .oppositeHK => 1600

def Style.excess : Style → ℕ
  | .independent => 56
  | .flat | .markedCHF | .oppositeHK => 64
  | .markedHF | .oppositeHF | .slotHFK => 72
  | .markedHFK | .slotHF => 40
  | .slotHK => 48

def Style.rate : Style → Bool → ℕ
  | .independent, _ => 912
  | .flat, _ | .slotHK, _ => 896
  | .markedHF, false => 832
  | .slotHF, false => 960
  | .markedHF, true | .slotHF, true => 896
  | .markedCHF, false | .oppositeHF, false => 992
  | _, _ => 928

def Layout.extra : Layout → ℕ
  | .independent => QDouble.addBoth
  | .marked m => QDouble.addMark m
  | .one a opp => QDouble.addOne a opp

theorem Layout.main_count (l : Layout) : Joint.amount hit l = l.style.cap := by
  cases l with
  | independent => decide +kernel
  | marked m => cases m <;> decide +kernel
  | one a b => cases a <;> cases b <;> decide +kernel

theorem Layout.excess_count (l : Layout) : l.extra ≤ l.style.excess := by
  cases l with
  | independent => decide +kernel
  | marked m => cases m <;> decide +kernel
  | one a b => cases a <;> cases b <;> decide +kernel

theorem Layout.ordinary_count (l : Layout) : Joint.amount Joint.strong l = l.style.rate l.reversed := by
  cases l with
  | independent => decide +kernel
  | marked m => cases m <;> decide +kernel
  | one a b => cases a <;> cases b <;> decide +kernel

end Reservations.Selection.System.Transfer.LowerPanel
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Layout.main_count
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Layout.excess_count
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Layout.ordinary_count
