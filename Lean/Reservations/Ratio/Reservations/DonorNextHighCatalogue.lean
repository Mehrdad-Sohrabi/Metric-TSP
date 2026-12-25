import Reservations.DonorNextHighFree
/-! # §13. The upper single-representation sheets by cost range

Every stored incidence is checked against the certified row. In an
unowned residual the two positions use separate groups. The Q dummy
for this last case cannot occur and is never asserted to be listed.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.HigherOne
open DonorTickets
set_option maxHeartbeats 10000000
set_option maxRecDepth 21000

inductive Band where
  | bare0 | bare1 | bare2 | bare3 | full0 | full1 | full2 | full3 | long0 | long1 | long2 | short0 | short1 | short2 | both0 | both1 | both2

structure Code where
  col : Bool
  off : ℕ
  cap : ℕ
  tariff : ℕ
  has : Bool
  name : ℕ
  source : ℕ
  debit : ℕ

def Band.code : Band → Code
  | .bare0 => ⟨false,0,768,1120,false,369,512,0⟩
  | .bare1 => ⟨false,0,1600,1120,true,369,512,0⟩
  | .bare2 => ⟨false,0,1792,1088,true,369,512,0⟩
  | .bare3 => ⟨false,0,1856,1056,true,369,512,0⟩
  | .full0 => ⟨false,130,768,1120,false,369,448,112⟩
  | .full1 => ⟨false,130,1600,1120,true,369,448,112⟩
  | .full2 => ⟨false,130,1792,1088,true,369,448,112⟩
  | .full3 => ⟨false,130,1856,1056,true,369,448,112⟩
  | .long0 => ⟨true,0,768,1120,false,158,512,0⟩
  | .long1 => ⟨true,0,1600,1120,true,158,512,0⟩
  | .long2 => ⟨true,0,1792,1088,true,158,512,0⟩
  | .short0 => ⟨true,52,768,1120,false,158,464,35⟩
  | .short1 => ⟨true,52,1600,1120,true,158,464,35⟩
  | .short2 => ⟨true,52,1792,1088,true,158,464,35⟩
  | .both0 => ⟨true,130,768,1120,false,158,400,112⟩
  | .both1 => ⟨true,130,1600,1120,true,158,400,112⟩
  | .both2 => ⟨true,130,1792,1088,true,158,400,112⟩

def Band.sheet : Band → SingleSheet
  | .bare0 => ⟨⟨⟨330,512⟩,[⟨0,Absent.g199⟩,⟨1,Absent.g120⟩]⟩,⟨0,Absent.g199⟩,⟨1,Absent.g120⟩,⟨1,Absent.g105⟩⟩
  | .bare1 => ⟨⟨⟨1162,2176⟩,[⟨0,Absent.g151⟩,⟨0,Absent.g152⟩,⟨1,Absent.g105⟩,⟨1,Absent.g106⟩]⟩,⟨0,Absent.g151⟩,⟨0,Absent.g152⟩,⟨1,Absent.g105⟩⟩
  | .bare2 => ⟨⟨⟨1354,2560⟩,[⟨0,Absent.g119⟩,⟨0,Absent.g120⟩,⟨1,Absent.g93⟩,⟨1,Absent.g94⟩]⟩,⟨0,Absent.g119⟩,⟨0,Absent.g120⟩,⟨1,Absent.g93⟩⟩
  | .bare3 => ⟨⟨⟨1418,2688⟩,[⟨0,Absent.g199⟩,⟨0,Absent.g120⟩,⟨1,Absent.g57⟩,⟨1,Absent.g58⟩]⟩,⟨0,Absent.g199⟩,⟨0,Absent.g120⟩,⟨1,Absent.g57⟩⟩
  | .full0 => ⟨⟨⟨394,416⟩,[⟨0,Absent.g201⟩,⟨1,Absent.g122⟩]⟩,⟨0,Absent.g201⟩,⟨1,Absent.g122⟩,⟨1,Absent.g107⟩⟩
  | .full1 => ⟨⟨⟨1226,2080⟩,[⟨0,Absent.g153⟩,⟨0,Absent.g154⟩,⟨1,Absent.g107⟩,⟨1,Absent.g108⟩]⟩,⟨0,Absent.g153⟩,⟨0,Absent.g154⟩,⟨1,Absent.g107⟩⟩
  | .full2 => ⟨⟨⟨1418,2464⟩,[⟨0,Absent.g121⟩,⟨0,Absent.g122⟩,⟨1,Absent.g95⟩,⟨1,Absent.g96⟩]⟩,⟨0,Absent.g121⟩,⟨0,Absent.g122⟩,⟨1,Absent.g95⟩⟩
  | .full3 => ⟨⟨⟨1482,2592⟩,[⟨0,Absent.g201⟩,⟨0,Absent.g122⟩,⟨1,Absent.g59⟩,⟨1,Absent.g60⟩]⟩,⟨0,Absent.g201⟩,⟨0,Absent.g122⟩,⟨1,Absent.g59⟩⟩
  | .long0 => ⟨⟨⟨541,512⟩,[⟨0,Present.g114⟩,⟨1,Present.g115⟩]⟩,⟨0,Present.g114⟩,⟨1,Present.g115⟩,⟨1,Present.g95⟩⟩
  | .long1 => ⟨⟨⟨1373,2176⟩,[⟨0,Present.g143⟩,⟨0,Present.g144⟩,⟨1,Present.g95⟩,⟨1,Present.g96⟩]⟩,⟨0,Present.g143⟩,⟨0,Present.g144⟩,⟨1,Present.g95⟩⟩
  | .long2 => ⟨⟨⟨1565,2560⟩,[⟨0,Present.g114⟩,⟨0,Present.g115⟩,⟨1,Present.g85⟩,⟨1,Present.g86⟩]⟩,⟨0,Present.g114⟩,⟨0,Present.g115⟩,⟨1,Present.g85⟩⟩
  | .short0 => ⟨⟨⟨589,538⟩,[⟨0,Present.g116⟩,⟨1,Present.g117⟩]⟩,⟨0,Present.g116⟩,⟨1,Present.g117⟩,⟨1,Present.g97⟩⟩
  | .short1 => ⟨⟨⟨1421,2202⟩,[⟨0,Present.g145⟩,⟨0,Present.g146⟩,⟨1,Present.g97⟩,⟨1,Present.g98⟩]⟩,⟨0,Present.g145⟩,⟨0,Present.g146⟩,⟨1,Present.g97⟩⟩
  | .short2 => ⟨⟨⟨1613,2586⟩,[⟨0,Present.g116⟩,⟨0,Present.g117⟩,⟨1,Present.g87⟩,⟨1,Present.g88⟩]⟩,⟨0,Present.g116⟩,⟨0,Present.g117⟩,⟨1,Present.g87⟩⟩
  | .both0 => ⟨⟨⟨653,512⟩,[⟨0,Present.g118⟩,⟨1,Present.g119⟩]⟩,⟨0,Present.g118⟩,⟨1,Present.g119⟩,⟨1,Present.g99⟩⟩
  | .both1 => ⟨⟨⟨1485,2176⟩,[⟨0,Present.g147⟩,⟨0,Present.g148⟩,⟨1,Present.g99⟩,⟨1,Present.g100⟩]⟩,⟨0,Present.g147⟩,⟨0,Present.g148⟩,⟨1,Present.g99⟩⟩
  | .both2 => ⟨⟨⟨1677,2560⟩,[⟨0,Present.g118⟩,⟨0,Present.g119⟩,⟨1,Present.g89⟩,⟨1,Present.g90⟩]⟩,⟨0,Present.g118⟩,⟨0,Present.g119⟩,⟨1,Present.g89⟩⟩

theorem Band.member (b : Band) :
    b.sheet.record ∈ Score.actual.rows b.code.col := by
  cases b
  · exact List.mem_of_getElem? (i:=27) rfl
  · exact List.mem_of_getElem? (i:=68) rfl
  · exact List.mem_of_getElem? (i:=94) rfl
  · exact List.mem_of_getElem? (i:=125) rfl
  · exact List.mem_of_getElem? (i:=14) rfl
  · exact List.mem_of_getElem? (i:=51) rfl
  · exact List.mem_of_getElem? (i:=73) rfl
  · exact List.mem_of_getElem? (i:=80) rfl
  · exact List.mem_of_getElem? (i:=34) rfl
  · exact List.mem_of_getElem? (i:=78) rfl
  · exact List.mem_of_getElem? (i:=102) rfl
  · exact List.mem_of_getElem? (i:=35) rfl
  · exact List.mem_of_getElem? (i:=88) rfl
  · exact List.mem_of_getElem? (i:=105) rfl
  · exact List.mem_of_getElem? (i:=32) rfl
  · exact List.mem_of_getElem? (i:=67) rfl
  · exact List.mem_of_getElem? (i:=99) rfl

theorem Band.upper (b : Band) : b.sheet.upper ∈ b.sheet.record.ports := by
  cases b <;> exact List.mem_of_getElem? (i:=0) rfl

theorem Band.lower (b : Band) : b.sheet.lower ∈ b.sheet.record.ports := by
  cases b <;> exact List.mem_of_getElem? (i:=1) rfl

theorem Band.complete (b : Band) (h : b.code.has = true) : b.sheet.full ∈ b.sheet.record.ports := by
  cases b <;> first | contradiction | exact List.mem_of_getElem? (i:=2) rfl

theorem Band.complement (b : Band) (h : b.sheet.upper.group = b.sheet.lower.group) : b.code.has = true := by
  cases b <;> first | rfl | contradiction

theorem Band.turn (b : Band) (h : b.code.has = true) :
    b.sheet.upper.group ≠ b.sheet.full.group ∧ b.sheet.lower.group ≠ b.sheet.full.group := by
  cases b <;> first | contradiction | decide +kernel

def conforms (v : Port) (d : ℕ) (r : Role) (f l : Bool) : Prop :=
  v.role = r ∧ v.represented = f ∧ v.cat = 5 ∧ v.reps = 1 ∧ v.offset = d ∧
  v.lower = l ∧ v.highDouble = false

theorem Band.tags (b : Band) :
    conforms b.sheet.upper.side.port b.code.off .R false false ∧
    conforms b.sheet.lower.side.port b.code.off .R false true ∧
    conforms b.sheet.full.side.port b.code.off .Q true false := by
  cases b <;> repeat' constructor

theorem Band.charges (b : Band) :
    let c := b.code
    let t := b.sheet.record.cost
    c.cap + 443 ≤ t.one + c.source + c.name ∧
    2 * c.cap ≤ t.two + 2*(c.source + c.debit) := by
  cases b <;> decide +kernel

theorem Band.pays (b : Band) : QSingle.Pays b.code.col b.sheet.full.side.port b.code.tariff := by
  apply QSingle.pays
  cases b <;> decide +kernel

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.HigherOne
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HigherOne.Band.member
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HigherOne.Band.pays
