import Reservations.DonorAdvanceSkyPeer

/-! # §13. High double records, grouped by the four ordinary profiles

The five columns distinguish the two absent and three present
offset choices. Each record carries all three physical groups.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)
open DoubleSheet

inductive Kind
  | fh | cfh | hu | chu | fhu | cfhu | fresh | peak | flat
  deriving DecidableEq

inductive Mode
  | bare | full | long | short | both
  deriving DecidableEq

def kind : Option Shape → Kind
  | some .fh | some .ck => .fh
  | some .cfh | some .cfk => .cfh
  | some .hu | some .cfku => .hu
  | some .chu | some .cku => .chu
  | some .fhu | some .fku => .fhu
  | some .cfhu | some .ku => .cfhu
  | some .hk | some .cfhk | none => .fresh
  | some .chk | some .fhk | some .hku | some .cfhku => .peak
  | _ => .flat

def reverse : Option Shape → Bool
  | some .ck | some .cfk | some .cfku | some .cku | some .fku | some .ku => true
  | _ => false

def Mode.form : Mode → DoubleSheet.Form
  | .bare => .highBare
  | .full => .highFull
  | .long => .highLong
  | .short => .highShort
  | .both => .highBoth

def mode (q : D.SinglePair k) : Mode :=
  if D.Represented (D.mark q.k) then
    if D.Represented (D.mark q.i) then .both
    else if shortUpper q then .short else .long
  else if D.Represented (D.mark q.i) then .full else .bare

theorem mode_key (g : Good q) : which q = (mode q).form := by
  have off : ¬low q := (show D.height (D.mark q.k) = D.ht q.i from g.1).not_gt
  simp only [which,ite_eq_right off,mode]
  split_ifs <;> rfl

def Kind.extra : Kind → ℕ
  | .fh | .hu | .cfhu | .fresh => 72
  | .peak => 40
  | _ => 64

def rowData : Kind → Mode → Pair × Score.Side × Score.Side × Score.Side × Score.Side × Score.Side × Score.Side
  | .fh, .bare => ⟨⟨1466,2784⟩,Absent.g115,Absent.g191,Absent.g81,Absent.g82,Absent.g131,Absent.g157⟩
  | .fh, .full => ⟨⟨1466,2560⟩,Absent.g116,Absent.g192,Absent.g83,Absent.g84,Absent.g132,Absent.g158⟩
  | .fh, .long => ⟨⟨1709,2716⟩,Present.g109,Present.g171,Present.g71,Present.g72,Present.g127,Present.g149⟩
  | .fh, .short => ⟨⟨1709,2716⟩,Present.g110,Present.g172,Present.g73,Present.g74,Present.g128,Present.g150⟩
  | .fh, .both => ⟨⟨1741,2648⟩,Present.g111,Present.g173,Present.g75,Present.g76,Present.g129,Present.g151⟩
  | .cfh, .bare => ⟨⟨1114,2080⟩,Absent.g173,Absent.g191,Absent.g73,Absent.g74,Absent.g141,Absent.g157⟩
  | .cfh, .full => ⟨⟨1162,1952⟩,Absent.g174,Absent.g192,Absent.g75,Absent.g76,Absent.g142,Absent.g158⟩
  | .cfh, .long => ⟨⟨1357,2012⟩,Present.g156,Present.g171,Present.g65,Present.g66,Present.g136,Present.g149⟩
  | .cfh, .short => ⟨⟨1357,2012⟩,Present.g157,Present.g172,Present.g67,Present.g68,Present.g137,Present.g150⟩
  | .cfh, .both => ⟨⟨1389,1944⟩,Present.g158,Present.g173,Present.g69,Present.g70,Present.g138,Present.g151⟩
  | .hu, .bare => ⟨⟨1466,2784⟩,Absent.g173,Absent.g203,Absent.g81,Absent.g82,Absent.g141,Absent.g157⟩
  | .hu, .full => ⟨⟨1466,2560⟩,Absent.g174,Absent.g204,Absent.g83,Absent.g84,Absent.g142,Absent.g158⟩
  | .hu, .long => ⟨⟨1709,2716⟩,Present.g156,Present.g188,Present.g71,Present.g72,Present.g136,Present.g149⟩
  | .hu, .short => ⟨⟨1709,2716⟩,Present.g157,Present.g189,Present.g73,Present.g74,Present.g137,Present.g150⟩
  | .hu, .both => ⟨⟨1741,2648⟩,Present.g158,Present.g190,Present.g75,Present.g76,Present.g138,Present.g151⟩
  | .chu, .bare => ⟨⟨1402,2656⟩,Absent.g115,Absent.g203,Absent.g73,Absent.g74,Absent.g131,Absent.g157⟩
  | .chu, .full => ⟨⟨1450,2528⟩,Absent.g116,Absent.g204,Absent.g75,Absent.g76,Absent.g132,Absent.g158⟩
  | .chu, .long => ⟨⟨1645,2588⟩,Present.g109,Present.g188,Present.g65,Present.g66,Present.g127,Present.g149⟩
  | .chu, .short => ⟨⟨1645,2588⟩,Present.g110,Present.g189,Present.g67,Present.g68,Present.g128,Present.g150⟩
  | .chu, .both => ⟨⟨1677,2520⟩,Present.g111,Present.g190,Present.g69,Present.g70,Present.g129,Present.g151⟩
  | .fhu, .bare => ⟨⟨1402,2656⟩,Absent.g115,Absent.g129,Absent.g73,Absent.g74,Absent.g131,Absent.g157⟩
  | .fhu, .full => ⟨⟨1450,2528⟩,Absent.g116,Absent.g130,Absent.g75,Absent.g76,Absent.g132,Absent.g158⟩
  | .fhu, .long => ⟨⟨1645,2588⟩,Present.g109,Present.g124,Present.g65,Present.g66,Present.g127,Present.g149⟩
  | .fhu, .short => ⟨⟨1645,2588⟩,Present.g110,Present.g125,Present.g67,Present.g68,Present.g128,Present.g150⟩
  | .fhu, .both => ⟨⟨1677,2520⟩,Present.g111,Present.g126,Present.g69,Present.g70,Present.g129,Present.g151⟩
  | .cfhu, .bare => ⟨⟨1466,2784⟩,Absent.g173,Absent.g129,Absent.g81,Absent.g82,Absent.g141,Absent.g157⟩
  | .cfhu, .full => ⟨⟨1466,2560⟩,Absent.g174,Absent.g130,Absent.g83,Absent.g84,Absent.g142,Absent.g158⟩
  | .cfhu, .long => ⟨⟨1709,2716⟩,Present.g156,Present.g124,Present.g71,Present.g72,Present.g136,Present.g149⟩
  | .cfhu, .short => ⟨⟨1709,2716⟩,Present.g157,Present.g125,Present.g73,Present.g74,Present.g137,Present.g150⟩
  | .cfhu, .both => ⟨⟨1741,2648⟩,Present.g158,Present.g126,Present.g75,Present.g76,Present.g138,Present.g151⟩
  | .fresh, .bare => ⟨⟨1498,2848⟩,Absent.g137,Absent.g157,Absent.g81,Absent.g82,Absent.g137,Absent.g157⟩
  | .fresh, .full => ⟨⟨1514,2656⟩,Absent.g138,Absent.g158,Absent.g83,Absent.g84,Absent.g138,Absent.g158⟩
  | .fresh, .long => ⟨⟨1741,2780⟩,Present.g133,Present.g149,Present.g71,Present.g72,Present.g133,Present.g149⟩
  | .fresh, .short => ⟨⟨1741,2780⟩,Present.g134,Present.g150,Present.g73,Present.g74,Present.g134,Present.g150⟩
  | .fresh, .both => ⟨⟨1773,2712⟩,Present.g135,Present.g151,Present.g75,Present.g76,Present.g135,Present.g151⟩
  | .peak, .bare => ⟨⟨1482,2816⟩,Absent.g141,Absent.g157,Absent.g53,Absent.g54,Absent.g141,Absent.g157⟩
  | .peak, .full => ⟨⟨1530,2688⟩,Absent.g142,Absent.g158,Absent.g55,Absent.g56,Absent.g142,Absent.g158⟩
  | .peak, .long => ⟨⟨1677,2652⟩,Present.g136,Present.g149,Present.g65,Present.g66,Present.g136,Present.g149⟩
  | .peak, .short => ⟨⟨1741,2780⟩,Present.g137,Present.g150,Present.g49,Present.g50,Present.g137,Present.g150⟩
  | .peak, .both => ⟨⟨1709,2584⟩,Present.g138,Present.g151,Present.g69,Present.g70,Present.g138,Present.g151⟩
  | .flat, .bare => ⟨⟨1434,2720⟩,Absent.g141,Absent.g157,Absent.g73,Absent.g74,Absent.g141,Absent.g157⟩
  | .flat, .full => ⟨⟨1482,2592⟩,Absent.g142,Absent.g158,Absent.g75,Absent.g76,Absent.g142,Absent.g158⟩
  | .flat, .long => ⟨⟨1677,2652⟩,Present.g136,Present.g149,Present.g65,Present.g66,Present.g136,Present.g149⟩
  | .flat, .short => ⟨⟨1677,2652⟩,Present.g137,Present.g150,Present.g67,Present.g68,Present.g137,Present.g150⟩
  | .flat, .both => ⟨⟨1709,2584⟩,Present.g138,Present.g151,Present.g69,Present.g70,Present.g138,Present.g151⟩

def sheet (u : Kind) (m : Mode) : DoubleSheet :=
  let ⟨prices,a,b,q,q',c,d⟩ := rowData u m
  let record : Score.Record := ⟨prices,[⟨0,a⟩,⟨0,b⟩,⟨1,q⟩,⟨1,q'⟩,⟨2,c⟩,⟨2,d⟩]⟩
  ⟨record,⟨0,a⟩,⟨0,b⟩,⟨2,c⟩,⟨2,d⟩,⟨1,q⟩⟩

set_option maxHeartbeats 26000000

theorem listed (u : Kind) (m : Mode) : (sheet u m).record ∈ Score.actual.rows m.form.info.col := by
  cases u <;> cases m
  · exact List.mem_of_getElem? (i:=146) rfl
  · exact List.mem_of_getElem? (i:=97) rfl
  · exact List.mem_of_getElem? (i:=146) rfl
  · exact List.mem_of_getElem? (i:=162) rfl
  · exact List.mem_of_getElem? (i:=124) rfl
  · exact List.mem_of_getElem? (i:=72) rfl
  · exact List.mem_of_getElem? (i:=55) rfl
  · exact List.mem_of_getElem? (i:=82) rfl
  · exact List.mem_of_getElem? (i:=84) rfl
  · exact List.mem_of_getElem? (i:=63) rfl
  · exact List.mem_of_getElem? (i:=151) rfl
  · exact List.mem_of_getElem? (i:=102) rfl
  · exact List.mem_of_getElem? (i:=151) rfl
  · exact List.mem_of_getElem? (i:=167) rfl
  · exact List.mem_of_getElem? (i:=129) rfl
  · exact List.mem_of_getElem? (i:=135) rfl
  · exact List.mem_of_getElem? (i:=88) rfl
  · exact List.mem_of_getElem? (i:=119) rfl
  · exact List.mem_of_getElem? (i:=136) rfl
  · exact List.mem_of_getElem? (i:=109) rfl
  · exact List.mem_of_getElem? (i:=134) rfl
  · exact List.mem_of_getElem? (i:=87) rfl
  · exact List.mem_of_getElem? (i:=118) rfl
  · exact List.mem_of_getElem? (i:=135) rfl
  · exact List.mem_of_getElem? (i:=108) rfl
  · exact List.mem_of_getElem? (i:=150) rfl
  · exact List.mem_of_getElem? (i:=101) rfl
  · exact List.mem_of_getElem? (i:=150) rfl
  · exact List.mem_of_getElem? (i:=166) rfl
  · exact List.mem_of_getElem? (i:=128) rfl
  · exact List.mem_of_getElem? (i:=167) rfl
  · exact List.mem_of_getElem? (i:=117) rfl
  · exact List.mem_of_getElem? (i:=161) rfl
  · exact List.mem_of_getElem? (i:=176) rfl
  · exact List.mem_of_getElem? (i:=145) rfl
  · exact List.mem_of_getElem? (i:=173) rfl
  · exact List.mem_of_getElem? (i:=130) rfl
  · exact List.mem_of_getElem? (i:=134) rfl
  · exact List.mem_of_getElem? (i:=179) rfl
  · exact List.mem_of_getElem? (i:=117) rfl
  · exact List.mem_of_getElem? (i:=143) rfl
  · exact List.mem_of_getElem? (i:=92) rfl
  · exact List.mem_of_getElem? (i:=134) rfl
  · exact List.mem_of_getElem? (i:=153) rfl
  · exact List.mem_of_getElem? (i:=117) rfl

theorem positions (u : Kind) (m : Mode) : (sheet u m).Positions := by
  cases u <;> cases m <;> constructor <;>
    first | exact ⟨List.mem_of_getElem? (i:=0) rfl,List.mem_of_getElem? (i:=1) rfl⟩ |
      exact ⟨List.mem_of_getElem? (i:=4) rfl,List.mem_of_getElem? (i:=5) rfl⟩ |
      exact List.mem_of_getElem? (i:=2) rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem tags (u : Kind) (m : Mode) :
    let c := m.form.info
    let r := sheet u m
    conforms r.upper.side.port c.cat c.off .R false false ∧
    conforms r.lower.side.port c.cat c.off .R false true ∧
    conforms r.upper'.side.port c.cat c.off .R false false ∧
    conforms r.lower'.side.port c.cat c.off .R false true ∧
    conforms r.full.side.port c.cat c.off .Q true false := by
  cases u <;> cases m <;> repeat' constructor

theorem payment (u : Kind) (m : Mode) :
    QSingle.Pays m.form.info.col (sheet u m).full.side.port (1024 + u.extra) := by
  apply QSingle.pays
  cases u <;> cases m <;> decide +kernel

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.payment
