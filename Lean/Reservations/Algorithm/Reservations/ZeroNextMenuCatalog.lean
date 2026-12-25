import Reservations.ZeroNextMenuSelect

/-!
# §13. Single unpaired lower catalog

Each case is indexed by the mask relation and by the representation
of the upper and lower marks. Within each case the ownership bit
selects the primary price and the extra two ports.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne
open DonorTickets
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

inductive Index where
  | r000000 | r000001 | r000010 | r000011 | r010100 | r010101 | r011000 | r011001 | r011010 | r011011 | r011100 | r011101 | r011110 | r011111 | r100100 | r100101 | r100110 | r100111 | r101100 | r101101 | r110100 | r110101 | r110110 | r110111 | r111100 | r111101 | r111110 | r111111
namespace Index

structure Label where
  form : Form
  col : Bool
  flag : Bool

def label : Index → Label
  | .r000000 => ⟨.free,false,false⟩
  | .r000001 => ⟨.free,false,true⟩
  | .r000010 => ⟨.free,true,false⟩
  | .r000011 => ⟨.free,true,true⟩
  | .r010100 => ⟨.d0101,false,false⟩
  | .r010101 => ⟨.d0101,false,true⟩
  | .r011000 => ⟨.d0110,false,false⟩
  | .r011001 => ⟨.d0110,false,true⟩
  | .r011010 => ⟨.d0110,true,false⟩
  | .r011011 => ⟨.d0110,true,true⟩
  | .r011100 => ⟨.d0111,false,false⟩
  | .r011101 => ⟨.d0111,false,true⟩
  | .r011110 => ⟨.d0111,true,false⟩
  | .r011111 => ⟨.d0111,true,true⟩
  | .r100100 => ⟨.d1001,false,false⟩
  | .r100101 => ⟨.d1001,false,true⟩
  | .r100110 => ⟨.d1001,true,false⟩
  | .r100111 => ⟨.d1001,true,true⟩
  | .r101100 => ⟨.d1011,false,false⟩
  | .r101101 => ⟨.d1011,false,true⟩
  | .r110100 => ⟨.d1101,false,false⟩
  | .r110101 => ⟨.d1101,false,true⟩
  | .r110110 => ⟨.d1101,true,false⟩
  | .r110111 => ⟨.d1101,true,true⟩
  | .r111100 => ⟨.d1111,false,false⟩
  | .r111101 => ⟨.d1111,false,true⟩
  | .r111110 => ⟨.d1111,true,false⟩
  | .r111111 => ⟨.d1111,true,true⟩

def of (f : Form) (u t : Bool) : Index :=
  match f,u,t with
  | .free,false,false => .r000000
  | .free,false,true => .r000001
  | .free,true,false => .r000010
  | .free,true,true => .r000011
  | .d0101,false,false => .r010100
  | .d0101,false,true => .r010101
  | .d0110,false,false => .r011000
  | .d0110,false,true => .r011001
  | .d0110,true,false => .r011010
  | .d0110,true,true => .r011011
  | .d0111,false,false => .r011100
  | .d0111,false,true => .r011101
  | .d0111,true,false => .r011110
  | .d0111,true,true => .r011111
  | .d1001,false,false => .r100100
  | .d1001,false,true => .r100101
  | .d1001,true,false => .r100110
  | .d1001,true,true => .r100111
  | .d1011,false,false => .r101100
  | .d1011,false,true => .r101101
  | .d1101,false,false => .r110100
  | .d1101,false,true => .r110101
  | .d1101,true,false => .r110110
  | .d1101,true,true => .r110111
  | .d1111,false,false => .r111100
  | .d1111,false,true => .r111101
  | .d1111,true,false => .r111110
  | .d1111,true,true => .r111111
  | _,_,_ => .r000000

theorem of_label (f : Form) (u t : Bool) (ok : f.block = true → u = false) :
    (Index.of f u t).label = ⟨f,u,t⟩ := by
  cases f <;> cases u <;> cases t <;> first | rfl | have e := ok rfl; contradiction

def sheet : Index → Bool → SingleSheet
  | .r000000,false => ⟨⟨⟨298,448⟩,[⟨0,Absent.g145⟩,⟨1,Absent.g146⟩]⟩,⟨0,Absent.g145⟩,⟨1,Absent.g146⟩,⟨1,Absent.g85⟩⟩
  | .r000000,true => ⟨⟨⟨1258,2368⟩,[⟨0,Absent.g145⟩,⟨0,Absent.g146⟩,⟨1,Absent.g85⟩,⟨1,Absent.g87⟩]⟩,⟨0,Absent.g145⟩,⟨0,Absent.g146⟩,⟨1,Absent.g85⟩⟩
  | .r000001,false => ⟨⟨⟨426,480⟩,[⟨0,Absent.g147⟩,⟨1,Absent.g148⟩]⟩,⟨0,Absent.g147⟩,⟨1,Absent.g148⟩,⟨1,Absent.g89⟩⟩
  | .r000001,true => ⟨⟨⟨1386,2400⟩,[⟨0,Absent.g147⟩,⟨0,Absent.g148⟩,⟨1,Absent.g89⟩,⟨1,Absent.g91⟩]⟩,⟨0,Absent.g147⟩,⟨0,Absent.g148⟩,⟨1,Absent.g89⟩⟩
  | .r000010,false => ⟨⟨⟨465,448⟩,[⟨0,Present.g139⟩,⟨1,Present.g140⟩]⟩,⟨0,Present.g139⟩,⟨1,Present.g140⟩,⟨1,Present.g77⟩⟩
  | .r000010,true => ⟨⟨⟨1425,2368⟩,[⟨0,Present.g139⟩,⟨0,Present.g140⟩,⟨1,Present.g77⟩,⟨1,Present.g79⟩]⟩,⟨0,Present.g139⟩,⟨0,Present.g140⟩,⟨1,Present.g77⟩⟩
  | .r000011,false => ⟨⟨⟨625,544⟩,[⟨0,Present.g141⟩,⟨1,Present.g142⟩]⟩,⟨0,Present.g141⟩,⟨1,Present.g142⟩,⟨1,Present.g81⟩⟩
  | .r000011,true => ⟨⟨⟨1585,2464⟩,[⟨0,Present.g141⟩,⟨0,Present.g142⟩,⟨1,Present.g81⟩,⟨1,Present.g83⟩]⟩,⟨0,Present.g141⟩,⟨0,Present.g142⟩,⟨1,Present.g81⟩⟩
  | .r010100,false => ⟨⟨⟨0,0⟩,[⟨0,Absent.g179⟩,⟨1,Absent.g180⟩]⟩,⟨0,Absent.g179⟩,⟨1,Absent.g180⟩,⟨1,Absent.g85⟩⟩
  | .r010100,true => ⟨⟨⟨938,1728⟩,[⟨0,Absent.g179⟩,⟨0,Absent.g180⟩,⟨1,Absent.g85⟩,⟨1,Absent.g87⟩]⟩,⟨0,Absent.g179⟩,⟨0,Absent.g180⟩,⟨1,Absent.g85⟩⟩
  | .r010101,false => ⟨⟨⟨42,0⟩,[⟨0,Absent.g181⟩,⟨1,Absent.g182⟩]⟩,⟨0,Absent.g181⟩,⟨1,Absent.g182⟩,⟨1,Absent.g89⟩⟩
  | .r010101,true => ⟨⟨⟨1066,1760⟩,[⟨0,Absent.g181⟩,⟨0,Absent.g182⟩,⟨1,Absent.g89⟩,⟨1,Absent.g91⟩]⟩,⟨0,Absent.g181⟩,⟨0,Absent.g182⟩,⟨1,Absent.g89⟩⟩
  | .r011000,false => ⟨⟨⟨298,448⟩,[⟨0,Absent.g197⟩,⟨1,Absent.g180⟩]⟩,⟨0,Absent.g197⟩,⟨1,Absent.g180⟩,⟨1,Absent.g85⟩⟩
  | .r011000,true => ⟨⟨⟨1258,2368⟩,[⟨0,Absent.g197⟩,⟨0,Absent.g180⟩,⟨1,Absent.g85⟩,⟨1,Absent.g87⟩]⟩,⟨0,Absent.g197⟩,⟨0,Absent.g180⟩,⟨1,Absent.g85⟩⟩
  | .r011001,false => ⟨⟨⟨426,480⟩,[⟨0,Absent.g198⟩,⟨1,Absent.g182⟩]⟩,⟨0,Absent.g198⟩,⟨1,Absent.g182⟩,⟨1,Absent.g89⟩⟩
  | .r011001,true => ⟨⟨⟨1386,2400⟩,[⟨0,Absent.g198⟩,⟨0,Absent.g182⟩,⟨1,Absent.g89⟩,⟨1,Absent.g91⟩]⟩,⟨0,Absent.g198⟩,⟨0,Absent.g182⟩,⟨1,Absent.g89⟩⟩
  | .r011010,false => ⟨⟨⟨465,448⟩,[⟨0,Present.g180⟩,⟨1,Present.g160⟩]⟩,⟨0,Present.g180⟩,⟨1,Present.g160⟩,⟨1,Present.g77⟩⟩
  | .r011010,true => ⟨⟨⟨1425,2368⟩,[⟨0,Present.g180⟩,⟨0,Present.g160⟩,⟨1,Present.g77⟩,⟨1,Present.g79⟩]⟩,⟨0,Present.g180⟩,⟨0,Present.g160⟩,⟨1,Present.g77⟩⟩
  | .r011011,false => ⟨⟨⟨625,544⟩,[⟨0,Present.g181⟩,⟨1,Present.g162⟩]⟩,⟨0,Present.g181⟩,⟨1,Present.g162⟩,⟨1,Present.g81⟩⟩
  | .r011011,true => ⟨⟨⟨1585,2464⟩,[⟨0,Present.g181⟩,⟨0,Present.g162⟩,⟨1,Present.g81⟩,⟨1,Present.g83⟩]⟩,⟨0,Present.g181⟩,⟨0,Present.g162⟩,⟨1,Present.g81⟩⟩
  | .r011100,false => ⟨⟨⟨298,448⟩,[⟨0,Absent.g117⟩,⟨1,Absent.g180⟩]⟩,⟨0,Absent.g117⟩,⟨1,Absent.g180⟩,⟨1,Absent.g101⟩⟩
  | .r011100,true => ⟨⟨⟨1194,2240⟩,[⟨0,Absent.g117⟩,⟨0,Absent.g180⟩,⟨1,Absent.g101⟩,⟨1,Absent.g102⟩]⟩,⟨0,Absent.g117⟩,⟨0,Absent.g180⟩,⟨1,Absent.g101⟩⟩
  | .r011101,false => ⟨⟨⟨426,480⟩,[⟨0,Absent.g118⟩,⟨1,Absent.g182⟩]⟩,⟨0,Absent.g118⟩,⟨1,Absent.g182⟩,⟨1,Absent.g103⟩⟩
  | .r011101,true => ⟨⟨⟨1322,2272⟩,[⟨0,Absent.g118⟩,⟨0,Absent.g182⟩,⟨1,Absent.g103⟩,⟨1,Absent.g104⟩]⟩,⟨0,Absent.g118⟩,⟨0,Absent.g182⟩,⟨1,Absent.g103⟩⟩
  | .r011110,false => ⟨⟨⟨465,448⟩,[⟨0,Present.g112⟩,⟨1,Present.g160⟩]⟩,⟨0,Present.g112⟩,⟨1,Present.g160⟩,⟨1,Present.g91⟩⟩
  | .r011110,true => ⟨⟨⟨1361,2240⟩,[⟨0,Present.g112⟩,⟨0,Present.g160⟩,⟨1,Present.g91⟩,⟨1,Present.g92⟩]⟩,⟨0,Present.g112⟩,⟨0,Present.g160⟩,⟨1,Present.g91⟩⟩
  | .r011111,false => ⟨⟨⟨625,544⟩,[⟨0,Present.g113⟩,⟨1,Present.g162⟩]⟩,⟨0,Present.g113⟩,⟨1,Present.g162⟩,⟨1,Present.g93⟩⟩
  | .r011111,true => ⟨⟨⟨1521,2336⟩,[⟨0,Present.g113⟩,⟨0,Present.g162⟩,⟨1,Present.g93⟩,⟨1,Present.g94⟩]⟩,⟨0,Present.g113⟩,⟨0,Present.g162⟩,⟨1,Present.g93⟩⟩
  | .r100100,false => ⟨⟨⟨170,192⟩,[⟨0,Absent.g205⟩,⟨1,Absent.g207⟩]⟩,⟨0,Absent.g205⟩,⟨1,Absent.g207⟩,⟨1,Absent.g86⟩⟩
  | .r100100,true => ⟨⟨⟨938,1728⟩,[⟨0,Absent.g205⟩,⟨0,Absent.g207⟩,⟨1,Absent.g86⟩,⟨1,Absent.g88⟩]⟩,⟨0,Absent.g205⟩,⟨0,Absent.g207⟩,⟨1,Absent.g86⟩⟩
  | .r100101,false => ⟨⟨⟨298,224⟩,[⟨0,Absent.g208⟩,⟨1,Absent.g210⟩]⟩,⟨0,Absent.g208⟩,⟨1,Absent.g210⟩,⟨1,Absent.g90⟩⟩
  | .r100101,true => ⟨⟨⟨1066,1760⟩,[⟨0,Absent.g208⟩,⟨0,Absent.g210⟩,⟨1,Absent.g90⟩,⟨1,Absent.g92⟩]⟩,⟨0,Absent.g208⟩,⟨0,Absent.g210⟩,⟨1,Absent.g90⟩⟩
  | .r100110,false => ⟨⟨⟨337,192⟩,[⟨0,Present.g191⟩,⟨1,Present.g193⟩]⟩,⟨0,Present.g191⟩,⟨1,Present.g193⟩,⟨1,Present.g78⟩⟩
  | .r100110,true => ⟨⟨⟨1105,1728⟩,[⟨0,Present.g191⟩,⟨0,Present.g193⟩,⟨1,Present.g78⟩,⟨1,Present.g80⟩]⟩,⟨0,Present.g191⟩,⟨0,Present.g193⟩,⟨1,Present.g78⟩⟩
  | .r100111,false => ⟨⟨⟨497,288⟩,[⟨0,Present.g194⟩,⟨1,Present.g196⟩]⟩,⟨0,Present.g194⟩,⟨1,Present.g196⟩,⟨1,Present.g82⟩⟩
  | .r100111,true => ⟨⟨⟨1265,1824⟩,[⟨0,Present.g194⟩,⟨0,Present.g196⟩,⟨1,Present.g82⟩,⟨1,Present.g84⟩]⟩,⟨0,Present.g194⟩,⟨0,Present.g196⟩,⟨1,Present.g82⟩⟩
  | .r101100,false => ⟨⟨⟨42,0⟩,[⟨0,Absent.g169⟩,⟨1,Absent.g206⟩]⟩,⟨0,Absent.g169⟩,⟨1,Absent.g206⟩,⟨1,Absent.g21⟩⟩
  | .r101100,true => ⟨⟨⟨1194,2240⟩,[⟨0,Absent.g169⟩,⟨0,Absent.g206⟩,⟨1,Absent.g21⟩,⟨1,Absent.g22⟩]⟩,⟨0,Absent.g169⟩,⟨0,Absent.g206⟩,⟨1,Absent.g21⟩⟩
  | .r101101,false => ⟨⟨⟨170,0⟩,[⟨0,Absent.g170⟩,⟨1,Absent.g209⟩]⟩,⟨0,Absent.g170⟩,⟨1,Absent.g209⟩,⟨1,Absent.g23⟩⟩
  | .r101101,true => ⟨⟨⟨1322,2272⟩,[⟨0,Absent.g170⟩,⟨0,Absent.g209⟩,⟨1,Absent.g23⟩,⟨1,Absent.g24⟩]⟩,⟨0,Absent.g170⟩,⟨0,Absent.g209⟩,⟨1,Absent.g23⟩⟩
  | .r110100,false => ⟨⟨⟨426,704⟩,[⟨0,Absent.g123⟩,⟨1,Absent.g124⟩]⟩,⟨0,Absent.g123⟩,⟨1,Absent.g124⟩,⟨1,Absent.g85⟩⟩
  | .r110100,true => ⟨⟨⟨1450,2752⟩,[⟨0,Absent.g123⟩,⟨0,Absent.g124⟩,⟨1,Absent.g85⟩,⟨1,Absent.g87⟩]⟩,⟨0,Absent.g123⟩,⟨0,Absent.g124⟩,⟨1,Absent.g85⟩⟩
  | .r110101,false => ⟨⟨⟨554,736⟩,[⟨0,Absent.g125⟩,⟨1,Absent.g126⟩]⟩,⟨0,Absent.g125⟩,⟨1,Absent.g126⟩,⟨1,Absent.g89⟩⟩
  | .r110101,true => ⟨⟨⟨1578,2784⟩,[⟨0,Absent.g125⟩,⟨0,Absent.g126⟩,⟨1,Absent.g89⟩,⟨1,Absent.g91⟩]⟩,⟨0,Absent.g125⟩,⟨0,Absent.g126⟩,⟨1,Absent.g89⟩⟩
  | .r110110,false => ⟨⟨⟨593,704⟩,[⟨0,Present.g120⟩,⟨1,Present.g121⟩]⟩,⟨0,Present.g120⟩,⟨1,Present.g121⟩,⟨1,Present.g77⟩⟩
  | .r110110,true => ⟨⟨⟨1617,2752⟩,[⟨0,Present.g120⟩,⟨0,Present.g121⟩,⟨1,Present.g77⟩,⟨1,Present.g79⟩]⟩,⟨0,Present.g120⟩,⟨0,Present.g121⟩,⟨1,Present.g77⟩⟩
  | .r110111,false => ⟨⟨⟨753,800⟩,[⟨0,Present.g122⟩,⟨1,Present.g123⟩]⟩,⟨0,Present.g122⟩,⟨1,Present.g123⟩,⟨1,Present.g81⟩⟩
  | .r110111,true => ⟨⟨⟨1777,2848⟩,[⟨0,Present.g122⟩,⟨0,Present.g123⟩,⟨1,Present.g81⟩,⟨1,Present.g83⟩]⟩,⟨0,Present.g122⟩,⟨0,Present.g123⟩,⟨1,Present.g81⟩⟩
  | .r111100,false => ⟨⟨⟨298,448⟩,[⟨0,Absent.g189⟩,⟨1,Absent.g124⟩]⟩,⟨0,Absent.g189⟩,⟨1,Absent.g124⟩,⟨1,Absent.g101⟩⟩
  | .r111100,true => ⟨⟨⟨1194,2240⟩,[⟨0,Absent.g189⟩,⟨0,Absent.g124⟩,⟨1,Absent.g101⟩,⟨1,Absent.g102⟩]⟩,⟨0,Absent.g189⟩,⟨0,Absent.g124⟩,⟨1,Absent.g101⟩⟩
  | .r111101,false => ⟨⟨⟨426,480⟩,[⟨0,Absent.g190⟩,⟨1,Absent.g126⟩]⟩,⟨0,Absent.g190⟩,⟨1,Absent.g126⟩,⟨1,Absent.g103⟩⟩
  | .r111101,true => ⟨⟨⟨1322,2272⟩,[⟨0,Absent.g190⟩,⟨0,Absent.g126⟩,⟨1,Absent.g103⟩,⟨1,Absent.g104⟩]⟩,⟨0,Absent.g190⟩,⟨0,Absent.g126⟩,⟨1,Absent.g103⟩⟩
  | .r111110,false => ⟨⟨⟨465,448⟩,[⟨0,Present.g169⟩,⟨1,Present.g121⟩]⟩,⟨0,Present.g169⟩,⟨1,Present.g121⟩,⟨1,Present.g91⟩⟩
  | .r111110,true => ⟨⟨⟨1361,2240⟩,[⟨0,Present.g169⟩,⟨0,Present.g121⟩,⟨1,Present.g91⟩,⟨1,Present.g92⟩]⟩,⟨0,Present.g169⟩,⟨0,Present.g121⟩,⟨1,Present.g91⟩⟩
  | .r111111,false => ⟨⟨⟨625,544⟩,[⟨0,Present.g170⟩,⟨1,Present.g123⟩]⟩,⟨0,Present.g170⟩,⟨1,Present.g123⟩,⟨1,Present.g93⟩⟩
  | .r111111,true => ⟨⟨⟨1521,2336⟩,[⟨0,Present.g170⟩,⟨0,Present.g123⟩,⟨1,Present.g93⟩,⟨1,Present.g94⟩]⟩,⟨0,Present.g170⟩,⟨0,Present.g123⟩,⟨1,Present.g93⟩⟩

theorem member (r : Index) (o : Bool) :
    (r.sheet o).record ∈ Score.actual.rows r.label.col := by
  cases r <;> cases o
  · exact List.mem_of_getElem? (i:=37) rfl
  · exact List.mem_of_getElem? (i:=140) rfl
  · exact List.mem_of_getElem? (i:=33) rfl
  · exact List.mem_of_getElem? (i:=95) rfl
  · exact List.mem_of_getElem? (i:=44) rfl
  · exact List.mem_of_getElem? (i:=132) rfl
  · exact List.mem_of_getElem? (i:=40) rfl
  · exact List.mem_of_getElem? (i:=103) rfl
  · exact List.mem_of_getElem? (i:=8) rfl
  · exact List.mem_of_getElem? (i:=63) rfl
  · exact List.mem_of_getElem? (i:=1) rfl
  · exact List.mem_of_getElem? (i:=56) rfl
  · exact List.mem_of_getElem? (i:=39) rfl
  · exact List.mem_of_getElem? (i:=142) rfl
  · exact List.mem_of_getElem? (i:=35) rfl
  · exact List.mem_of_getElem? (i:=96) rfl
  · exact List.mem_of_getElem? (i:=46) rfl
  · exact List.mem_of_getElem? (i:=133) rfl
  · exact List.mem_of_getElem? (i:=42) rfl
  · exact List.mem_of_getElem? (i:=104) rfl
  · exact List.mem_of_getElem? (i:=36) rfl
  · exact List.mem_of_getElem? (i:=119) rfl
  · exact List.mem_of_getElem? (i:=32) rfl
  · exact List.mem_of_getElem? (i:=81) rfl
  · exact List.mem_of_getElem? (i:=43) rfl
  · exact List.mem_of_getElem? (i:=113) rfl
  · exact List.mem_of_getElem? (i:=39) rfl
  · exact List.mem_of_getElem? (i:=96) rfl
  · exact List.mem_of_getElem? (i:=30) rfl
  · exact List.mem_of_getElem? (i:=64) rfl
  · exact List.mem_of_getElem? (i:=23) rfl
  · exact List.mem_of_getElem? (i:=57) rfl
  · exact List.mem_of_getElem? (i:=37) rfl
  · exact List.mem_of_getElem? (i:=74) rfl
  · exact List.mem_of_getElem? (i:=29) rfl
  · exact List.mem_of_getElem? (i:=54) rfl
  · exact List.mem_of_getElem? (i:=21) rfl
  · exact List.mem_of_getElem? (i:=121) rfl
  · exact List.mem_of_getElem? (i:=10) rfl
  · exact List.mem_of_getElem? (i:=82) rfl
  · exact List.mem_of_getElem? (i:=42) rfl
  · exact List.mem_of_getElem? (i:=176) rfl
  · exact List.mem_of_getElem? (i:=40) rfl
  · exact List.mem_of_getElem? (i:=168) rfl
  · exact List.mem_of_getElem? (i:=49) rfl
  · exact List.mem_of_getElem? (i:=180) rfl
  · exact List.mem_of_getElem? (i:=47) rfl
  · exact List.mem_of_getElem? (i:=169) rfl
  · exact List.mem_of_getElem? (i:=38) rfl
  · exact List.mem_of_getElem? (i:=123) rfl
  · exact List.mem_of_getElem? (i:=34) rfl
  · exact List.mem_of_getElem? (i:=83) rfl
  · exact List.mem_of_getElem? (i:=45) rfl
  · exact List.mem_of_getElem? (i:=115) rfl
  · exact List.mem_of_getElem? (i:=41) rfl
  · exact List.mem_of_getElem? (i:=98) rfl

end Index
end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.Index.member
