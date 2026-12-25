import Reservations.DonorNextTwiceTags

/-!
# §13. Double residual sheets

For each column and offset fix a literal record in the certified list.
Index the two representations by their upper slot. If there is a P
position, order the representations to put it in group zero.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet
open DonorTickets
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000

inductive Form where
  | pairedBare | pairedFull | lowBare | lowFull | highBare | highFull | highLong | highShort | highBoth

def Form.table : Form → DoubleSheet
  | .pairedBare => ⟨⟨⟨1354,2560⟩,[⟨0,Absent.g2⟩,⟨0,Absent.g10⟩,⟨1,Absent.g25⟩,⟨1,Absent.g26⟩,⟨2,Absent.g167⟩,⟨2,Absent.g155⟩]⟩,⟨0,Absent.g2⟩,⟨0,Absent.g10⟩,⟨2,Absent.g167⟩,⟨2,Absent.g155⟩,⟨1,Absent.g25⟩⟩
  | .pairedFull => ⟨⟨⟨1354,2336⟩,[⟨0,Absent.g3⟩,⟨0,Absent.g11⟩,⟨1,Absent.g27⟩,⟨1,Absent.g28⟩,⟨2,Absent.g168⟩,⟨2,Absent.g156⟩]⟩,⟨0,Absent.g3⟩,⟨0,Absent.g11⟩,⟨2,Absent.g168⟩,⟨2,Absent.g156⟩,⟨1,Absent.g27⟩⟩
  | .lowBare => ⟨⟨⟨1418,2688⟩,[⟨0,Absent.g139⟩,⟨0,Absent.g149⟩,⟨1,Absent.g45⟩,⟨1,Absent.g46⟩,⟨2,Absent.g139⟩,⟨2,Absent.g149⟩]⟩,⟨0,Absent.g139⟩,⟨0,Absent.g149⟩,⟨2,Absent.g139⟩,⟨2,Absent.g149⟩,⟨1,Absent.g45⟩⟩
  | .lowFull => ⟨⟨⟨1514,2656⟩,[⟨0,Absent.g140⟩,⟨0,Absent.g150⟩,⟨1,Absent.g47⟩,⟨1,Absent.g48⟩,⟨2,Absent.g140⟩,⟨2,Absent.g150⟩]⟩,⟨0,Absent.g140⟩,⟨0,Absent.g150⟩,⟨2,Absent.g140⟩,⟨2,Absent.g150⟩,⟨1,Absent.g47⟩⟩
  | .highBare => ⟨⟨⟨1498,2848⟩,[⟨0,Absent.g137⟩,⟨0,Absent.g157⟩,⟨1,Absent.g81⟩,⟨1,Absent.g82⟩,⟨2,Absent.g137⟩,⟨2,Absent.g157⟩]⟩,⟨0,Absent.g137⟩,⟨0,Absent.g157⟩,⟨2,Absent.g137⟩,⟨2,Absent.g157⟩,⟨1,Absent.g81⟩⟩
  | .highFull => ⟨⟨⟨1530,2688⟩,[⟨0,Absent.g142⟩,⟨0,Absent.g158⟩,⟨1,Absent.g55⟩,⟨1,Absent.g56⟩,⟨2,Absent.g142⟩,⟨2,Absent.g158⟩]⟩,⟨0,Absent.g142⟩,⟨0,Absent.g158⟩,⟨2,Absent.g142⟩,⟨2,Absent.g158⟩,⟨1,Absent.g55⟩⟩
  | .highLong => ⟨⟨⟨1741,2780⟩,[⟨0,Present.g133⟩,⟨0,Present.g149⟩,⟨1,Present.g71⟩,⟨1,Present.g72⟩,⟨2,Present.g133⟩,⟨2,Present.g149⟩]⟩,⟨0,Present.g133⟩,⟨0,Present.g149⟩,⟨2,Present.g133⟩,⟨2,Present.g149⟩,⟨1,Present.g71⟩⟩
  | .highShort => ⟨⟨⟨1741,2780⟩,[⟨0,Present.g137⟩,⟨0,Present.g150⟩,⟨1,Present.g49⟩,⟨1,Present.g50⟩,⟨2,Present.g137⟩,⟨2,Present.g150⟩]⟩,⟨0,Present.g137⟩,⟨0,Present.g150⟩,⟨2,Present.g137⟩,⟨2,Present.g150⟩,⟨1,Present.g49⟩⟩
  | .highBoth => ⟨⟨⟨1773,2712⟩,[⟨0,Present.g135⟩,⟨0,Present.g151⟩,⟨1,Present.g75⟩,⟨1,Present.g76⟩,⟨2,Present.g135⟩,⟨2,Present.g151⟩]⟩,⟨0,Present.g135⟩,⟨0,Present.g151⟩,⟨2,Present.g135⟩,⟨2,Present.g151⟩,⟨1,Present.g75⟩⟩

structure Info where
  col : Bool
  cat : ℕ
  off : ℕ
  mate : Bool
  fullCount : ℕ

def Form.info : Form → Info
  | .pairedBare => ⟨false,0,0,true,1080⟩
  | .pairedFull => ⟨false,0,130,true,1080⟩
  | .lowBare => ⟨false,0,0,false,1096⟩
  | .lowFull => ⟨false,0,130,false,1096⟩
  | .highBare => ⟨false,5,0,false,1116⟩
  | .highFull => ⟨false,5,130,false,1100⟩
  | .highLong => ⟨true,5,0,false,1116⟩
  | .highShort => ⟨true,5,52,false,1100⟩
  | .highBoth => ⟨true,5,130,false,1116⟩

theorem Form.member (f : Form) : f.table.record ∈ Score.actual.rows f.info.col := by
  cases f
  · exact List.mem_of_getElem? (i:=159) rfl
  · exact List.mem_of_getElem? (i:=109) rfl
  · exact List.mem_of_getElem? (i:=175) rfl
  · exact List.mem_of_getElem? (i:=145) rfl
  · exact List.mem_of_getElem? (i:=167) rfl
  · exact List.mem_of_getElem? (i:=130) rfl
  · exact List.mem_of_getElem? (i:=161) rfl
  · exact List.mem_of_getElem? (i:=179) rfl
  · exact List.mem_of_getElem? (i:=145) rfl

theorem Form.positions (f : Form) : f.table.Positions := by
  cases f <;> constructor <;>
    first | exact ⟨List.mem_of_getElem? (i:=0) rfl,List.mem_of_getElem? (i:=1) rfl⟩ |
      exact ⟨List.mem_of_getElem? (i:=4) rfl,List.mem_of_getElem? (i:=5) rfl⟩ |
      exact List.mem_of_getElem? (i:=2) rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Form.tags (f : Form) :
    let c := f.info
    let r := f.table
    conforms r.upper.side.port c.cat c.off (if c.mate then .D else .R) false false ∧
    conforms r.lower.side.port c.cat c.off (if c.mate then .P else .R) (c.mate && (c.off == 130)) true ∧
    conforms r.upper'.side.port c.cat c.off .R false false ∧
    conforms r.lower'.side.port c.cat c.off .R false true ∧
    conforms r.full.side.port c.cat c.off .Q true false ∧
    r.full.side.port.total = c.fullCount := by
  cases f <;> repeat' constructor

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.Form.member
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.Form.tags
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.Form.positions
