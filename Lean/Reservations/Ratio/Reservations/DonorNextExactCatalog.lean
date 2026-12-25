import Reservations.DonorNextExactForm

/-! # §13. Certified tables for all admissible high forms -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact
open DonorTickets
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
inductive Index where
  | r000000 | r000001 | r000010 | r000011 | r000012 | r010100 | r010101 | r010110 | r010111 | r010112 | r011000 | r011001 | r011010 | r011011 | r011012 | r011100 | r011101 | r011110 | r011111 | r011112 | r100100 | r100101 | r100110 | r100111 | r100112 | r101100 | r101101 | r110100 | r110101 | r110110 | r110111 | r110112 | r111000 | r111001 | r111100 | r111101 | r111110 | r111111 | r111112

namespace Index
structure Label where
  form : Form
  col : Bool
  off : ℕ

def label : Index → Label
  | .r000000 => ⟨.free,false,0⟩
  | .r000001 => ⟨.free,false,130⟩
  | .r000010 => ⟨.free,true,0⟩
  | .r000011 => ⟨.free,true,130⟩
  | .r000012 => ⟨.free,true,52⟩
  | .r010100 => ⟨.d0101,false,0⟩
  | .r010101 => ⟨.d0101,false,130⟩
  | .r010110 => ⟨.d0101,true,0⟩
  | .r010111 => ⟨.d0101,true,130⟩
  | .r010112 => ⟨.d0101,true,52⟩
  | .r011000 => ⟨.d0110,false,0⟩
  | .r011001 => ⟨.d0110,false,130⟩
  | .r011010 => ⟨.d0110,true,0⟩
  | .r011011 => ⟨.d0110,true,130⟩
  | .r011012 => ⟨.d0110,true,52⟩
  | .r011100 => ⟨.d0111,false,0⟩
  | .r011101 => ⟨.d0111,false,130⟩
  | .r011110 => ⟨.d0111,true,0⟩
  | .r011111 => ⟨.d0111,true,130⟩
  | .r011112 => ⟨.d0111,true,52⟩
  | .r100100 => ⟨.d1001,false,0⟩
  | .r100101 => ⟨.d1001,false,130⟩
  | .r100110 => ⟨.d1001,true,0⟩
  | .r100111 => ⟨.d1001,true,130⟩
  | .r100112 => ⟨.d1001,true,52⟩
  | .r101100 => ⟨.d1011,false,0⟩
  | .r101101 => ⟨.d1011,false,130⟩
  | .r110100 => ⟨.d1101,false,0⟩
  | .r110101 => ⟨.d1101,false,130⟩
  | .r110110 => ⟨.d1101,true,0⟩
  | .r110111 => ⟨.d1101,true,130⟩
  | .r110112 => ⟨.d1101,true,52⟩
  | .r111000 => ⟨.d1110,false,0⟩
  | .r111001 => ⟨.d1110,false,130⟩
  | .r111100 => ⟨.d1111,false,0⟩
  | .r111101 => ⟨.d1111,false,130⟩
  | .r111110 => ⟨.d1111,true,0⟩
  | .r111111 => ⟨.d1111,true,130⟩
  | .r111112 => ⟨.d1111,true,52⟩

def select (r : Form) (u : Bool) (d : ℕ) : Index :=
  match r,u,d with
  | .free, false, 0 => .r000000
  | .free, false, 130 => .r000001
  | .free, true, 0 => .r000010
  | .free, true, 130 => .r000011
  | .free, true, 52 => .r000012
  | .d0101, false, 0 => .r010100
  | .d0101, false, 130 => .r010101
  | .d0101, true, 0 => .r010110
  | .d0101, true, 130 => .r010111
  | .d0101, true, 52 => .r010112
  | .d0110, false, 0 => .r011000
  | .d0110, false, 130 => .r011001
  | .d0110, true, 0 => .r011010
  | .d0110, true, 130 => .r011011
  | .d0110, true, 52 => .r011012
  | .d0111, false, 0 => .r011100
  | .d0111, false, 130 => .r011101
  | .d0111, true, 0 => .r011110
  | .d0111, true, 130 => .r011111
  | .d0111, true, 52 => .r011112
  | .d1001, false, 0 => .r100100
  | .d1001, false, 130 => .r100101
  | .d1001, true, 0 => .r100110
  | .d1001, true, 130 => .r100111
  | .d1001, true, 52 => .r100112
  | .d1011, false, 0 => .r101100
  | .d1011, false, 130 => .r101101
  | .d1101, false, 0 => .r110100
  | .d1101, false, 130 => .r110101
  | .d1101, true, 0 => .r110110
  | .d1101, true, 130 => .r110111
  | .d1101, true, 52 => .r110112
  | .d1110, false, 0 => .r111000
  | .d1110, false, 130 => .r111001
  | .d1111, false, 0 => .r111100
  | .d1111, false, 130 => .r111101
  | .d1111, true, 0 => .r111110
  | .d1111, true, 130 => .r111111
  | .d1111, true, 52 => .r111112
  | _,_,_ => .r000000

def sheet : Index → Bool → SingleSheet
  | .r000000, false => ⟨⟨⟨202,256⟩,[⟨0,Absent.g151⟩,⟨1,Absent.g152⟩]⟩,⟨0,Absent.g151⟩,⟨1,Absent.g152⟩,⟨1,Absent.g105⟩⟩
  | .r000000, true => ⟨⟨⟨1162,2176⟩,[⟨0,Absent.g151⟩,⟨0,Absent.g152⟩,⟨1,Absent.g105⟩,⟨1,Absent.g106⟩]⟩,⟨0,Absent.g151⟩,⟨0,Absent.g152⟩,⟨1,Absent.g105⟩⟩
  | .r000001, false => ⟨⟨⟨266,160⟩,[⟨0,Absent.g153⟩,⟨1,Absent.g154⟩]⟩,⟨0,Absent.g153⟩,⟨1,Absent.g154⟩,⟨1,Absent.g107⟩⟩
  | .r000001, true => ⟨⟨⟨1226,2080⟩,[⟨0,Absent.g153⟩,⟨0,Absent.g154⟩,⟨1,Absent.g107⟩,⟨1,Absent.g108⟩]⟩,⟨0,Absent.g153⟩,⟨0,Absent.g154⟩,⟨1,Absent.g107⟩⟩
  | .r000010, false => ⟨⟨⟨413,256⟩,[⟨0,Present.g143⟩,⟨1,Present.g144⟩]⟩,⟨0,Present.g143⟩,⟨1,Present.g144⟩,⟨1,Present.g95⟩⟩
  | .r000010, true => ⟨⟨⟨1373,2176⟩,[⟨0,Present.g143⟩,⟨0,Present.g144⟩,⟨1,Present.g95⟩,⟨1,Present.g96⟩]⟩,⟨0,Present.g143⟩,⟨0,Present.g144⟩,⟨1,Present.g95⟩⟩
  | .r000011, false => ⟨⟨⟨525,256⟩,[⟨0,Present.g147⟩,⟨1,Present.g148⟩]⟩,⟨0,Present.g147⟩,⟨1,Present.g148⟩,⟨1,Present.g99⟩⟩
  | .r000011, true => ⟨⟨⟨1485,2176⟩,[⟨0,Present.g147⟩,⟨0,Present.g148⟩,⟨1,Present.g99⟩,⟨1,Present.g100⟩]⟩,⟨0,Present.g147⟩,⟨0,Present.g148⟩,⟨1,Present.g99⟩⟩
  | .r000012, false => ⟨⟨⟨461,282⟩,[⟨0,Present.g145⟩,⟨1,Present.g146⟩]⟩,⟨0,Present.g145⟩,⟨1,Present.g146⟩,⟨1,Present.g97⟩⟩
  | .r000012, true => ⟨⟨⟨1421,2202⟩,[⟨0,Present.g145⟩,⟨0,Present.g146⟩,⟨1,Present.g97⟩,⟨1,Present.g98⟩]⟩,⟨0,Present.g145⟩,⟨0,Present.g146⟩,⟨1,Present.g97⟩⟩
  | .r010100, false => ⟨⟨⟨74,0⟩,[⟨0,Absent.g185⟩,⟨1,Absent.g186⟩]⟩,⟨0,Absent.g185⟩,⟨1,Absent.g186⟩,⟨1,Absent.g93⟩⟩
  | .r010100, true => ⟨⟨⟨1098,2048⟩,[⟨0,Absent.g185⟩,⟨0,Absent.g186⟩,⟨1,Absent.g93⟩,⟨1,Absent.g94⟩]⟩,⟨0,Absent.g185⟩,⟨0,Absent.g186⟩,⟨1,Absent.g93⟩⟩
  | .r010101, false => ⟨⟨⟨138,0⟩,[⟨0,Absent.g187⟩,⟨1,Absent.g188⟩]⟩,⟨0,Absent.g187⟩,⟨1,Absent.g188⟩,⟨1,Absent.g95⟩⟩
  | .r010101, true => ⟨⟨⟨1162,1952⟩,[⟨0,Absent.g187⟩,⟨0,Absent.g188⟩,⟨1,Absent.g95⟩,⟨1,Absent.g96⟩]⟩,⟨0,Absent.g187⟩,⟨0,Absent.g188⟩,⟨1,Absent.g95⟩⟩
  | .r010110, false => ⟨⟨⟨285,0⟩,[⟨0,Present.g163⟩,⟨1,Present.g164⟩]⟩,⟨0,Present.g163⟩,⟨1,Present.g164⟩,⟨1,Present.g85⟩⟩
  | .r010110, true => ⟨⟨⟨1309,2048⟩,[⟨0,Present.g163⟩,⟨0,Present.g164⟩,⟨1,Present.g85⟩,⟨1,Present.g86⟩]⟩,⟨0,Present.g163⟩,⟨0,Present.g164⟩,⟨1,Present.g85⟩⟩
  | .r010111, false => ⟨⟨⟨397,0⟩,[⟨0,Present.g167⟩,⟨1,Present.g168⟩]⟩,⟨0,Present.g167⟩,⟨1,Present.g168⟩,⟨1,Present.g89⟩⟩
  | .r010111, true => ⟨⟨⟨1421,2048⟩,[⟨0,Present.g167⟩,⟨0,Present.g168⟩,⟨1,Present.g89⟩,⟨1,Present.g90⟩]⟩,⟨0,Present.g167⟩,⟨0,Present.g168⟩,⟨1,Present.g89⟩⟩
  | .r010112, false => ⟨⟨⟨333,26⟩,[⟨0,Present.g165⟩,⟨1,Present.g166⟩]⟩,⟨0,Present.g165⟩,⟨1,Present.g166⟩,⟨1,Present.g87⟩⟩
  | .r010112, true => ⟨⟨⟨1357,2074⟩,[⟨0,Present.g165⟩,⟨0,Present.g166⟩,⟨1,Present.g87⟩,⟨1,Present.g88⟩]⟩,⟨0,Present.g165⟩,⟨0,Present.g166⟩,⟨1,Present.g87⟩⟩
  | .r011000, false => ⟨⟨⟨202,256⟩,[⟨0,Absent.g199⟩,⟨1,Absent.g186⟩]⟩,⟨0,Absent.g199⟩,⟨1,Absent.g186⟩,⟨1,Absent.g93⟩⟩
  | .r011000, true => ⟨⟨⟨1162,2176⟩,[⟨0,Absent.g199⟩,⟨0,Absent.g186⟩,⟨1,Absent.g93⟩,⟨1,Absent.g94⟩]⟩,⟨0,Absent.g199⟩,⟨0,Absent.g186⟩,⟨1,Absent.g93⟩⟩
  | .r011001, false => ⟨⟨⟨266,160⟩,[⟨0,Absent.g201⟩,⟨1,Absent.g188⟩]⟩,⟨0,Absent.g201⟩,⟨1,Absent.g188⟩,⟨1,Absent.g95⟩⟩
  | .r011001, true => ⟨⟨⟨1226,2080⟩,[⟨0,Absent.g201⟩,⟨0,Absent.g188⟩,⟨1,Absent.g95⟩,⟨1,Absent.g96⟩]⟩,⟨0,Absent.g201⟩,⟨0,Absent.g188⟩,⟨1,Absent.g95⟩⟩
  | .r011010, false => ⟨⟨⟨413,256⟩,[⟨0,Present.g182⟩,⟨1,Present.g164⟩]⟩,⟨0,Present.g182⟩,⟨1,Present.g164⟩,⟨1,Present.g85⟩⟩
  | .r011010, true => ⟨⟨⟨1373,2176⟩,[⟨0,Present.g182⟩,⟨0,Present.g164⟩,⟨1,Present.g85⟩,⟨1,Present.g86⟩]⟩,⟨0,Present.g182⟩,⟨0,Present.g164⟩,⟨1,Present.g85⟩⟩
  | .r011011, false => ⟨⟨⟨525,256⟩,[⟨0,Present.g186⟩,⟨1,Present.g168⟩]⟩,⟨0,Present.g186⟩,⟨1,Present.g168⟩,⟨1,Present.g89⟩⟩
  | .r011011, true => ⟨⟨⟨1485,2176⟩,[⟨0,Present.g186⟩,⟨0,Present.g168⟩,⟨1,Present.g89⟩,⟨1,Present.g90⟩]⟩,⟨0,Present.g186⟩,⟨0,Present.g168⟩,⟨1,Present.g89⟩⟩
  | .r011012, false => ⟨⟨⟨461,282⟩,[⟨0,Present.g184⟩,⟨1,Present.g166⟩]⟩,⟨0,Present.g184⟩,⟨1,Present.g166⟩,⟨1,Present.g87⟩⟩
  | .r011012, true => ⟨⟨⟨1421,2202⟩,[⟨0,Present.g184⟩,⟨0,Present.g166⟩,⟨1,Present.g87⟩,⟨1,Present.g88⟩]⟩,⟨0,Present.g184⟩,⟨0,Present.g166⟩,⟨1,Present.g87⟩⟩
  | .r011100, false => ⟨⟨⟨202,256⟩,[⟨0,Absent.g119⟩,⟨1,Absent.g186⟩]⟩,⟨0,Absent.g119⟩,⟨1,Absent.g186⟩,⟨1,Absent.g105⟩⟩
  | .r011100, true => ⟨⟨⟨1098,2048⟩,[⟨0,Absent.g119⟩,⟨0,Absent.g186⟩,⟨1,Absent.g105⟩,⟨1,Absent.g106⟩]⟩,⟨0,Absent.g119⟩,⟨0,Absent.g186⟩,⟨1,Absent.g105⟩⟩
  | .r011101, false => ⟨⟨⟨266,160⟩,[⟨0,Absent.g121⟩,⟨1,Absent.g188⟩]⟩,⟨0,Absent.g121⟩,⟨1,Absent.g188⟩,⟨1,Absent.g107⟩⟩
  | .r011101, true => ⟨⟨⟨1162,1952⟩,[⟨0,Absent.g121⟩,⟨0,Absent.g188⟩,⟨1,Absent.g107⟩,⟨1,Absent.g108⟩]⟩,⟨0,Absent.g121⟩,⟨0,Absent.g188⟩,⟨1,Absent.g107⟩⟩
  | .r011110, false => ⟨⟨⟨413,256⟩,[⟨0,Present.g114⟩,⟨1,Present.g164⟩]⟩,⟨0,Present.g114⟩,⟨1,Present.g164⟩,⟨1,Present.g95⟩⟩
  | .r011110, true => ⟨⟨⟨1309,2048⟩,[⟨0,Present.g114⟩,⟨0,Present.g164⟩,⟨1,Present.g95⟩,⟨1,Present.g96⟩]⟩,⟨0,Present.g114⟩,⟨0,Present.g164⟩,⟨1,Present.g95⟩⟩
  | .r011111, false => ⟨⟨⟨525,256⟩,[⟨0,Present.g118⟩,⟨1,Present.g168⟩]⟩,⟨0,Present.g118⟩,⟨1,Present.g168⟩,⟨1,Present.g99⟩⟩
  | .r011111, true => ⟨⟨⟨1421,2048⟩,[⟨0,Present.g118⟩,⟨0,Present.g168⟩,⟨1,Present.g99⟩,⟨1,Present.g100⟩]⟩,⟨0,Present.g118⟩,⟨0,Present.g168⟩,⟨1,Present.g99⟩⟩
  | .r011112, false => ⟨⟨⟨461,282⟩,[⟨0,Present.g116⟩,⟨1,Present.g166⟩]⟩,⟨0,Present.g116⟩,⟨1,Present.g166⟩,⟨1,Present.g97⟩⟩
  | .r011112, true => ⟨⟨⟨1357,2074⟩,[⟨0,Present.g116⟩,⟨0,Present.g166⟩,⟨1,Present.g97⟩,⟨1,Present.g98⟩]⟩,⟨0,Present.g116⟩,⟨0,Present.g166⟩,⟨1,Present.g97⟩⟩
  | .r100100, false => ⟨⟨⟨202,256⟩,[⟨0,Absent.g185⟩,⟨1,Absent.g200⟩]⟩,⟨0,Absent.g185⟩,⟨1,Absent.g200⟩,⟨1,Absent.g93⟩⟩
  | .r100100, true => ⟨⟨⟨1162,2176⟩,[⟨0,Absent.g185⟩,⟨0,Absent.g200⟩,⟨1,Absent.g93⟩,⟨1,Absent.g94⟩]⟩,⟨0,Absent.g185⟩,⟨0,Absent.g200⟩,⟨1,Absent.g93⟩⟩
  | .r100101, false => ⟨⟨⟨266,160⟩,[⟨0,Absent.g187⟩,⟨1,Absent.g202⟩]⟩,⟨0,Absent.g187⟩,⟨1,Absent.g202⟩,⟨1,Absent.g95⟩⟩
  | .r100101, true => ⟨⟨⟨1226,2080⟩,[⟨0,Absent.g187⟩,⟨0,Absent.g202⟩,⟨1,Absent.g95⟩,⟨1,Absent.g96⟩]⟩,⟨0,Absent.g187⟩,⟨0,Absent.g202⟩,⟨1,Absent.g95⟩⟩
  | .r100110, false => ⟨⟨⟨413,256⟩,[⟨0,Present.g163⟩,⟨1,Present.g183⟩]⟩,⟨0,Present.g163⟩,⟨1,Present.g183⟩,⟨1,Present.g85⟩⟩
  | .r100110, true => ⟨⟨⟨1373,2176⟩,[⟨0,Present.g163⟩,⟨0,Present.g183⟩,⟨1,Present.g85⟩,⟨1,Present.g86⟩]⟩,⟨0,Present.g163⟩,⟨0,Present.g183⟩,⟨1,Present.g85⟩⟩
  | .r100111, false => ⟨⟨⟨525,256⟩,[⟨0,Present.g167⟩,⟨1,Present.g187⟩]⟩,⟨0,Present.g167⟩,⟨1,Present.g187⟩,⟨1,Present.g89⟩⟩
  | .r100111, true => ⟨⟨⟨1485,2176⟩,[⟨0,Present.g167⟩,⟨0,Present.g187⟩,⟨1,Present.g89⟩,⟨1,Present.g90⟩]⟩,⟨0,Present.g167⟩,⟨0,Present.g187⟩,⟨1,Present.g89⟩⟩
  | .r100112, false => ⟨⟨⟨461,282⟩,[⟨0,Present.g165⟩,⟨1,Present.g185⟩]⟩,⟨0,Present.g165⟩,⟨1,Present.g185⟩,⟨1,Present.g87⟩⟩
  | .r100112, true => ⟨⟨⟨1421,2202⟩,[⟨0,Present.g165⟩,⟨0,Present.g185⟩,⟨1,Present.g87⟩,⟨1,Present.g88⟩]⟩,⟨0,Present.g165⟩,⟨0,Present.g185⟩,⟨1,Present.g87⟩⟩
  | .r101100, false => ⟨⟨⟨330,512⟩,[⟨0,Absent.g119⟩,⟨1,Absent.g200⟩]⟩,⟨0,Absent.g119⟩,⟨1,Absent.g200⟩,⟨1,Absent.g57⟩⟩
  | .r101100, true => ⟨⟨⟨1418,2688⟩,[⟨0,Absent.g119⟩,⟨0,Absent.g200⟩,⟨1,Absent.g57⟩,⟨1,Absent.g58⟩]⟩,⟨0,Absent.g119⟩,⟨0,Absent.g200⟩,⟨1,Absent.g57⟩⟩
  | .r101101, false => ⟨⟨⟨394,416⟩,[⟨0,Absent.g121⟩,⟨1,Absent.g202⟩]⟩,⟨0,Absent.g121⟩,⟨1,Absent.g202⟩,⟨1,Absent.g59⟩⟩
  | .r101101, true => ⟨⟨⟨1482,2592⟩,[⟨0,Absent.g121⟩,⟨0,Absent.g202⟩,⟨1,Absent.g59⟩,⟨1,Absent.g60⟩]⟩,⟨0,Absent.g121⟩,⟨0,Absent.g202⟩,⟨1,Absent.g59⟩⟩
  | .r110100, false => ⟨⟨⟨202,256⟩,[⟨0,Absent.g185⟩,⟨1,Absent.g120⟩]⟩,⟨0,Absent.g185⟩,⟨1,Absent.g120⟩,⟨1,Absent.g105⟩⟩
  | .r110100, true => ⟨⟨⟨1098,2048⟩,[⟨0,Absent.g185⟩,⟨0,Absent.g120⟩,⟨1,Absent.g105⟩,⟨1,Absent.g106⟩]⟩,⟨0,Absent.g185⟩,⟨0,Absent.g120⟩,⟨1,Absent.g105⟩⟩
  | .r110101, false => ⟨⟨⟨266,160⟩,[⟨0,Absent.g187⟩,⟨1,Absent.g122⟩]⟩,⟨0,Absent.g187⟩,⟨1,Absent.g122⟩,⟨1,Absent.g107⟩⟩
  | .r110101, true => ⟨⟨⟨1162,1952⟩,[⟨0,Absent.g187⟩,⟨0,Absent.g122⟩,⟨1,Absent.g107⟩,⟨1,Absent.g108⟩]⟩,⟨0,Absent.g187⟩,⟨0,Absent.g122⟩,⟨1,Absent.g107⟩⟩
  | .r110110, false => ⟨⟨⟨413,256⟩,[⟨0,Present.g163⟩,⟨1,Present.g115⟩]⟩,⟨0,Present.g163⟩,⟨1,Present.g115⟩,⟨1,Present.g95⟩⟩
  | .r110110, true => ⟨⟨⟨1309,2048⟩,[⟨0,Present.g163⟩,⟨0,Present.g115⟩,⟨1,Present.g95⟩,⟨1,Present.g96⟩]⟩,⟨0,Present.g163⟩,⟨0,Present.g115⟩,⟨1,Present.g95⟩⟩
  | .r110111, false => ⟨⟨⟨525,256⟩,[⟨0,Present.g167⟩,⟨1,Present.g119⟩]⟩,⟨0,Present.g167⟩,⟨1,Present.g119⟩,⟨1,Present.g99⟩⟩
  | .r110111, true => ⟨⟨⟨1421,2048⟩,[⟨0,Present.g167⟩,⟨0,Present.g119⟩,⟨1,Present.g99⟩,⟨1,Present.g100⟩]⟩,⟨0,Present.g167⟩,⟨0,Present.g119⟩,⟨1,Present.g99⟩⟩
  | .r110112, false => ⟨⟨⟨461,282⟩,[⟨0,Present.g165⟩,⟨1,Present.g117⟩]⟩,⟨0,Present.g165⟩,⟨1,Present.g117⟩,⟨1,Present.g97⟩⟩
  | .r110112, true => ⟨⟨⟨1357,2074⟩,[⟨0,Present.g165⟩,⟨0,Present.g117⟩,⟨1,Present.g97⟩,⟨1,Present.g98⟩]⟩,⟨0,Present.g165⟩,⟨0,Present.g117⟩,⟨1,Present.g97⟩⟩
  | .r111000, false => ⟨⟨⟨330,512⟩,[⟨0,Absent.g199⟩,⟨1,Absent.g120⟩]⟩,⟨0,Absent.g199⟩,⟨1,Absent.g120⟩,⟨1,Absent.g57⟩⟩
  | .r111000, true => ⟨⟨⟨1418,2688⟩,[⟨0,Absent.g199⟩,⟨0,Absent.g120⟩,⟨1,Absent.g57⟩,⟨1,Absent.g58⟩]⟩,⟨0,Absent.g199⟩,⟨0,Absent.g120⟩,⟨1,Absent.g57⟩⟩
  | .r111001, false => ⟨⟨⟨394,416⟩,[⟨0,Absent.g201⟩,⟨1,Absent.g122⟩]⟩,⟨0,Absent.g201⟩,⟨1,Absent.g122⟩,⟨1,Absent.g59⟩⟩
  | .r111001, true => ⟨⟨⟨1482,2592⟩,[⟨0,Absent.g201⟩,⟨0,Absent.g122⟩,⟨1,Absent.g59⟩,⟨1,Absent.g60⟩]⟩,⟨0,Absent.g201⟩,⟨0,Absent.g122⟩,⟨1,Absent.g59⟩⟩
  | .r111100, false => ⟨⟨⟨330,512⟩,[⟨0,Absent.g119⟩,⟨1,Absent.g120⟩]⟩,⟨0,Absent.g119⟩,⟨1,Absent.g120⟩,⟨1,Absent.g93⟩⟩
  | .r111100, true => ⟨⟨⟨1354,2560⟩,[⟨0,Absent.g119⟩,⟨0,Absent.g120⟩,⟨1,Absent.g93⟩,⟨1,Absent.g94⟩]⟩,⟨0,Absent.g119⟩,⟨0,Absent.g120⟩,⟨1,Absent.g93⟩⟩
  | .r111101, false => ⟨⟨⟨394,416⟩,[⟨0,Absent.g121⟩,⟨1,Absent.g122⟩]⟩,⟨0,Absent.g121⟩,⟨1,Absent.g122⟩,⟨1,Absent.g95⟩⟩
  | .r111101, true => ⟨⟨⟨1418,2464⟩,[⟨0,Absent.g121⟩,⟨0,Absent.g122⟩,⟨1,Absent.g95⟩,⟨1,Absent.g96⟩]⟩,⟨0,Absent.g121⟩,⟨0,Absent.g122⟩,⟨1,Absent.g95⟩⟩
  | .r111110, false => ⟨⟨⟨541,512⟩,[⟨0,Present.g114⟩,⟨1,Present.g115⟩]⟩,⟨0,Present.g114⟩,⟨1,Present.g115⟩,⟨1,Present.g85⟩⟩
  | .r111110, true => ⟨⟨⟨1565,2560⟩,[⟨0,Present.g114⟩,⟨0,Present.g115⟩,⟨1,Present.g85⟩,⟨1,Present.g86⟩]⟩,⟨0,Present.g114⟩,⟨0,Present.g115⟩,⟨1,Present.g85⟩⟩
  | .r111111, false => ⟨⟨⟨653,512⟩,[⟨0,Present.g118⟩,⟨1,Present.g119⟩]⟩,⟨0,Present.g118⟩,⟨1,Present.g119⟩,⟨1,Present.g89⟩⟩
  | .r111111, true => ⟨⟨⟨1677,2560⟩,[⟨0,Present.g118⟩,⟨0,Present.g119⟩,⟨1,Present.g89⟩,⟨1,Present.g90⟩]⟩,⟨0,Present.g118⟩,⟨0,Present.g119⟩,⟨1,Present.g89⟩⟩
  | .r111112, false => ⟨⟨⟨589,538⟩,[⟨0,Present.g116⟩,⟨1,Present.g117⟩]⟩,⟨0,Present.g116⟩,⟨1,Present.g117⟩,⟨1,Present.g87⟩⟩
  | .r111112, true => ⟨⟨⟨1613,2586⟩,[⟨0,Present.g116⟩,⟨0,Present.g117⟩,⟨1,Present.g87⟩,⟨1,Present.g88⟩]⟩,⟨0,Present.g116⟩,⟨0,Present.g117⟩,⟨1,Present.g87⟩⟩

end Index
open LocalBits Parity Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J}

def Exact (p : D.SinglePair j) (m : Menu (A:=A)) : Prop :=
  ∃ (s : Index) (o : Bool) (B : RowPair D (row p)), s.label.form.fits B ∧
    s.label.col = EmptyRow.col p ∧ m = ((s.sheet o).plan p).menu

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact
