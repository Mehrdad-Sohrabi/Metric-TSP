import Reservations.DonorAdvanceScale
import Reservations.DonorAdvanceSheet

/-! # §13. One absent-column record for each low double style

The third and fourth positions are the two complete-group candidates.
Here the third is used. The first and last two ordinary positions
belong to the two sides of the residual representation.
-/
namespace Reservations.Selection.System.Transfer.LowerPanel.Style
open Finset Parity Classical DonorTickets FixedShares FixedShares.PortLaw
open DoubleSheet
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

def rowData : Style → Bool → Pair × Score.Side × Score.Side × Score.Side × Score.Side × Score.Side × Score.Side
  | .independent, false => ⟨⟨1306,2464⟩,Absent.g159,Absent.g149,Absent.g61,Absent.g62,Absent.g159,Absent.g149⟩
  | .independent, true => ⟨⟨1418,2464⟩,Absent.g160,Absent.g150,Absent.g63,Absent.g64,Absent.g160,Absent.g150⟩
  | .flat, false => ⟨⟨1322,2496⟩,Absent.g143,Absent.g149,Absent.g69,Absent.g70,Absent.g143,Absent.g149⟩
  | .flat, true => ⟨⟨1434,2496⟩,Absent.g144,Absent.g150,Absent.g71,Absent.g72,Absent.g144,Absent.g150⟩
  | .markedHF, false => ⟨⟨1226,2304⟩,Absent.g135,Absent.g183,Absent.g77,Absent.g78,Absent.g143,Absent.g149⟩
  | .markedHF, true => ⟨⟨1338,2304⟩,Absent.g136,Absent.g184,Absent.g79,Absent.g80,Absent.g144,Absent.g150⟩
  | .markedHFK, false => ⟨⟨1354,2560⟩,Absent.g161,Absent.g149,Absent.g49,Absent.g50,Absent.g161,Absent.g149⟩
  | .markedHFK, true => ⟨⟨1466,2560⟩,Absent.g162,Absent.g150,Absent.g51,Absent.g52,Absent.g162,Absent.g150⟩
  | .markedCHF, false => ⟨⟨1194,2240⟩,Absent.g175,Absent.g183,Absent.g69,Absent.g70,Absent.g161,Absent.g149⟩
  | .markedCHF, true => ⟨⟨1306,2240⟩,Absent.g176,Absent.g184,Absent.g71,Absent.g72,Absent.g162,Absent.g150⟩
  | .slotHK, false => ⟨⟨1418,2688⟩,Absent.g139,Absent.g149,Absent.g45,Absent.g46,Absent.g139,Absent.g149⟩
  | .slotHK, true => ⟨⟨1514,2656⟩,Absent.g140,Absent.g150,Absent.g47,Absent.g48,Absent.g140,Absent.g150⟩
  | .slotHF, false => ⟨⟨1354,2560⟩,Absent.g171,Absent.g211,Absent.g37,Absent.g38,Absent.g139,Absent.g149⟩
  | .slotHF, true => ⟨⟨1466,2560⟩,Absent.g172,Absent.g212,Absent.g39,Absent.g40,Absent.g140,Absent.g150⟩
  | .slotHFK, false => ⟨⟨1226,2304⟩,Absent.g163,Absent.g149,Absent.g97,Absent.g98,Absent.g163,Absent.g149⟩
  | .slotHFK, true => ⟨⟨1338,2304⟩,Absent.g164,Absent.g150,Absent.g99,Absent.g100,Absent.g164,Absent.g150⟩
  | .oppositeHK, false => ⟨⟨1258,2368⟩,Absent.g161,Absent.g149,Absent.g69,Absent.g70,Absent.g161,Absent.g149⟩
  | .oppositeHK, true => ⟨⟨1370,2368⟩,Absent.g162,Absent.g150,Absent.g71,Absent.g72,Absent.g162,Absent.g150⟩
  | .oppositeHF, false => ⟨⟨1322,2496⟩,Absent.g177,Absent.g127,Absent.g77,Absent.g78,Absent.g161,Absent.g149⟩
  | .oppositeHF, true => ⟨⟨1434,2496⟩,Absent.g178,Absent.g128,Absent.g79,Absent.g80,Absent.g162,Absent.g150⟩

def sheet (f : Style) (o : Bool) : DoubleSheet :=
  let ⟨prices,u,l,q,q',v,k⟩ := rowData f o
  let record : Score.Record := ⟨prices,[⟨0,u⟩,⟨0,l⟩,⟨1,q⟩,⟨1,q'⟩,⟨2,v⟩,⟨2,k⟩]⟩
  ⟨record,⟨0,u⟩,⟨0,l⟩,⟨2,v⟩,⟨2,k⟩,⟨1,q⟩⟩

theorem listed (f : Style) (o : Bool) : (sheet f o).record ∈ Score.actual.rows false := by
  cases f <;> cases o
  · exact List.mem_of_getElem? (i:=153) rfl
  · exact List.mem_of_getElem? (i:=104) rfl
  · exact List.mem_of_getElem? (i:=155) rfl
  · exact List.mem_of_getElem? (i:=106) rfl
  · exact List.mem_of_getElem? (i:=131) rfl
  · exact List.mem_of_getElem? (i:=84) rfl
  · exact List.mem_of_getElem? (i:=170) rfl
  · exact List.mem_of_getElem? (i:=127) rfl
  · exact List.mem_of_getElem? (i:=122) rfl
  · exact List.mem_of_getElem? (i:=78) rfl
  · exact List.mem_of_getElem? (i:=175) rfl
  · exact List.mem_of_getElem? (i:=145) rfl
  · exact List.mem_of_getElem? (i:=171) rfl
  · exact List.mem_of_getElem? (i:=128) rfl
  · exact List.mem_of_getElem? (i:=133) rfl
  · exact List.mem_of_getElem? (i:=86) rfl
  · exact List.mem_of_getElem? (i:=141) rfl
  · exact List.mem_of_getElem? (i:=91) rfl
  · exact List.mem_of_getElem? (i:=157) rfl
  · exact List.mem_of_getElem? (i:=108) rfl

theorem positions (f : Style) (o : Bool) : (sheet f o).Positions := by
  cases f <;> cases o <;> constructor <;>
    first | exact ⟨List.mem_of_getElem? (i:=0) rfl,List.mem_of_getElem? (i:=1) rfl⟩ |
      exact ⟨List.mem_of_getElem? (i:=4) rfl,List.mem_of_getElem? (i:=5) rfl⟩ |
      exact List.mem_of_getElem? (i:=2) rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem tags (f : Style) (o : Bool) :
    let r := sheet f o
    let off := if o then 130 else 0
    conforms r.upper.side.port 0 off .R false false ∧
    conforms r.lower.side.port 0 off .R false true ∧
    conforms r.upper'.side.port 0 off .R false false ∧
    conforms r.lower'.side.port 0 off .R false true ∧
    conforms r.full.side.port 0 off .Q true false := by
  cases f <;> cases o <;> repeat' constructor

def covers (f : Style) (o : Bool) (p : Port) : Bool :=
  if p.role = .P ∧ p.represented = true then
    decide (1024 + f.excess ≤ p.weight (sheet f o).full.side.port ∧
      1024 + f.excess ≤ (sheet f o).full.side.port.weight p)
  else true

theorem all_pay (f : Style) (o : Bool) : (checkedColumns.ports false).all (covers f o) = true := by
  cases f <;> cases o <;> decide +kernel

theorem complete (f : Style) (o : Bool) (p : Port)
    (h : p ∈ checkedColumns.ports false) (a : p.role = .P) (b : p.represented = true) :
    1024 + f.excess ≤ p.weight (sheet f o).full.side.port ∧
      1024 + f.excess ≤ (sheet f o).full.side.port.weight p := by
  have y := List.all_eq_true.mp (all_pay f o) p h
  simpa only [covers,a,b,and_self,ite_true,decide_eq_true_eq] using y

end Reservations.Selection.System.Transfer.LowerPanel.Style
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Style.complete
