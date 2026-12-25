import Reservations.DonorNextSingle

/-!
# §13. Paired single-representation labels in the two columns

Each line below names one literal record of the certified table. At
category two the lower price requires a visible incidence of kind P.
In its absence the record has no P position and uses the larger price.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired
open DonorTickets
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000

inductive Style where
  | low00 | low01 | low10 | low11 | one00 | one01 | one10 | tieOff | tieOn | partnerOff | partnerOn | split

structure Data where
  col : Bool
  cat : ℕ
  flag : Bool
  showP : Bool
  designation : ℕ
  alpha : ℕ
  source : ℕ

def Data.offset (c : Data) := if c.flag then if c.cat = 0 then 130 else 52 else (0:ℕ)
def Data.debit (c : Data) := if c.flag then if c.cat = 0 then 112 else 35 else (0:ℕ)
def Data.capacity (c : Data) (o : Bool) := if o then if c.cat = 0 then 1792 else 1664 else (512:ℕ)

def Style.data : Style → Data
  | .low00 => ⟨false,0,false,true,369,192,448⟩
  | .low01 => ⟨false,0,true,true,369,192,448⟩
  | .low10 => ⟨true,0,false,true,202,192,448⟩
  | .low11 => ⟨true,0,true,true,202,192,448⟩
  | .one00 => ⟨false,1,false,true,211,128,320⟩
  | .one01 => ⟨false,1,true,true,211,128,320⟩
  | .one10 => ⟨true,1,false,true,176,128,320⟩
  | .tieOff => ⟨true,2,true,false,70,208,464⟩
  | .tieOn => ⟨true,2,true,true,105,208,464⟩
  | .partnerOff => ⟨true,2,true,false,70,160,384⟩
  | .partnerOn => ⟨true,2,true,true,105,160,384⟩
  | .split => ⟨true,3,true,true,105,192,448⟩

structure Diagram where
  record : Score.Record
  P : Score.Pick
  Dslot : Score.Pick
  Q : Score.Pick

def Style.diagram : Style → Bool → Diagram
  | .low00, false => ⟨⟨⟨138,128⟩,[⟨0,Absent.g0⟩,⟨1,Absent.g6⟩]⟩,⟨1,Absent.g6⟩,⟨0,Absent.g0⟩,⟨1,Absent.g13⟩⟩
  | .low00, true => ⟨⟨⟨1418,2688⟩,[⟨0,Absent.g0⟩,⟨0,Absent.g6⟩,⟨1,Absent.g13⟩,⟨1,Absent.g14⟩]⟩,⟨0,Absent.g6⟩,⟨0,Absent.g0⟩,⟨1,Absent.g13⟩⟩
  | .low01, false => ⟨⟨⟨138,0⟩,[⟨0,Absent.g1⟩,⟨1,Absent.g8⟩]⟩,⟨1,Absent.g8⟩,⟨0,Absent.g1⟩,⟨1,Absent.g15⟩⟩
  | .low01, true => ⟨⟨⟨1418,2464⟩,[⟨0,Absent.g1⟩,⟨0,Absent.g8⟩,⟨1,Absent.g15⟩,⟨1,Absent.g16⟩]⟩,⟨0,Absent.g8⟩,⟨0,Absent.g1⟩,⟨1,Absent.g15⟩⟩
  | .low10, false => ⟨⟨⟨305,128⟩,[⟨0,Present.g0⟩,⟨1,Present.g6⟩]⟩,⟨1,Present.g6⟩,⟨0,Present.g0⟩,⟨1,Present.g13⟩⟩
  | .low10, true => ⟨⟨⟨1585,2688⟩,[⟨0,Present.g0⟩,⟨0,Present.g6⟩,⟨1,Present.g13⟩,⟨1,Present.g14⟩]⟩,⟨0,Present.g6⟩,⟨0,Present.g0⟩,⟨1,Present.g13⟩⟩
  | .low11, false => ⟨⟨⟨305,0⟩,[⟨0,Present.g1⟩,⟨1,Present.g8⟩]⟩,⟨1,Present.g8⟩,⟨0,Present.g1⟩,⟨1,Present.g15⟩⟩
  | .low11, true => ⟨⟨⟨1585,2464⟩,[⟨0,Present.g1⟩,⟨0,Present.g8⟩,⟨1,Present.g15⟩,⟨1,Present.g16⟩]⟩,⟨0,Present.g8⟩,⟨0,Present.g1⟩,⟨1,Present.g15⟩⟩
  | .one00, false => ⟨⟨⟨424,384⟩,[⟨0,Absent.g7⟩,⟨1,Absent.g4⟩]⟩,⟨0,Absent.g7⟩,⟨1,Absent.g4⟩,⟨1,Absent.g17⟩⟩
  | .one00, true => ⟨⟨⟨1576,2688⟩,[⟨0,Absent.g7⟩,⟨0,Absent.g4⟩,⟨1,Absent.g17⟩,⟨1,Absent.g18⟩]⟩,⟨0,Absent.g7⟩,⟨0,Absent.g4⟩,⟨1,Absent.g17⟩⟩
  | .one01, false => ⟨⟨⟨424,314⟩,[⟨0,Absent.g9⟩,⟨1,Absent.g5⟩]⟩,⟨0,Absent.g9⟩,⟨1,Absent.g5⟩,⟨1,Absent.g19⟩⟩
  | .one01, true => ⟨⟨⟨1576,2618⟩,[⟨0,Absent.g9⟩,⟨0,Absent.g5⟩,⟨1,Absent.g19⟩,⟨1,Absent.g20⟩]⟩,⟨0,Absent.g9⟩,⟨0,Absent.g5⟩,⟨1,Absent.g19⟩⟩
  | .one10, false => ⟨⟨⟨459,384⟩,[⟨0,Present.g7⟩,⟨1,Present.g2⟩]⟩,⟨0,Present.g7⟩,⟨1,Present.g2⟩,⟨1,Present.g17⟩⟩
  | .one10, true => ⟨⟨⟨1611,2688⟩,[⟨0,Present.g7⟩,⟨0,Present.g2⟩,⟨1,Present.g17⟩,⟨1,Present.g18⟩]⟩,⟨0,Present.g7⟩,⟨0,Present.g2⟩,⟨1,Present.g17⟩⟩
  | .tieOff, false => ⟨⟨⟨421,26⟩,[⟨1,Present.g4⟩]⟩,⟨0,Present.g10⟩,⟨1,Present.g4⟩,⟨1,Present.g20⟩⟩
  | .tieOff, true => ⟨⟨⟨1573,2330⟩,[⟨0,Present.g4⟩,⟨1,Present.g20⟩,⟨1,Present.g22⟩]⟩,⟨0,Present.g10⟩,⟨0,Present.g4⟩,⟨1,Present.g20⟩⟩
  | .tieOn, false => ⟨⟨⟨386,26⟩,[⟨0,Present.g10⟩,⟨1,Present.g4⟩]⟩,⟨0,Present.g10⟩,⟨1,Present.g4⟩,⟨1,Present.g20⟩⟩
  | .tieOn, true => ⟨⟨⟨1538,2330⟩,[⟨0,Present.g10⟩,⟨0,Present.g4⟩,⟨1,Present.g20⟩,⟨1,Present.g22⟩]⟩,⟨0,Present.g10⟩,⟨0,Present.g4⟩,⟨1,Present.g20⟩⟩
  | .partnerOff, false => ⟨⟨⟨501,186⟩,[⟨1,Present.g3⟩]⟩,⟨0,Present.g9⟩,⟨1,Present.g3⟩,⟨1,Present.g19⟩⟩
  | .partnerOff, true => ⟨⟨⟨1653,2490⟩,[⟨0,Present.g3⟩,⟨1,Present.g19⟩,⟨1,Present.g21⟩]⟩,⟨0,Present.g9⟩,⟨0,Present.g3⟩,⟨1,Present.g19⟩⟩
  | .partnerOn, false => ⟨⟨⟨466,186⟩,[⟨0,Present.g9⟩,⟨1,Present.g3⟩]⟩,⟨0,Present.g9⟩,⟨1,Present.g3⟩,⟨1,Present.g19⟩⟩
  | .partnerOn, true => ⟨⟨⟨1618,2490⟩,[⟨0,Present.g9⟩,⟨0,Present.g3⟩,⟨1,Present.g19⟩,⟨1,Present.g21⟩]⟩,⟨0,Present.g9⟩,⟨0,Present.g3⟩,⟨1,Present.g19⟩⟩
  | .split, false => ⟨⟨⟨402,58⟩,[⟨0,Present.g11⟩,⟨1,Present.g5⟩]⟩,⟨0,Present.g11⟩,⟨1,Present.g5⟩,⟨1,Present.g23⟩⟩
  | .split, true => ⟨⟨⟨1554,2362⟩,[⟨0,Present.g11⟩,⟨0,Present.g5⟩,⟨1,Present.g23⟩,⟨1,Present.g24⟩]⟩,⟨0,Present.g11⟩,⟨0,Present.g5⟩,⟨1,Present.g23⟩⟩

theorem member (s : Style) (o : Bool) :
    (s.diagram o).record ∈ Score.actual.rows s.data.col := by
  cases s <;> cases o
  · exact List.mem_of_getElem? (i:=24) rfl
  · exact List.mem_of_getElem? (i:=174) rfl
  · exact List.mem_of_getElem? (i:=11) rfl
  · exact List.mem_of_getElem? (i:=138) rfl
  · exact List.mem_of_getElem? (i:=33) rfl
  · exact List.mem_of_getElem? (i:=177) rfl
  · exact List.mem_of_getElem? (i:=12) rfl
  · exact List.mem_of_getElem? (i:=131) rfl
  · exact List.mem_of_getElem? (i:=31) rfl
  · exact List.mem_of_getElem? (i:=158) rfl
  · exact List.mem_of_getElem? (i:=28) rfl
  · exact List.mem_of_getElem? (i:=144) rfl
  · exact List.mem_of_getElem? (i:=38) rfl
  · exact List.mem_of_getElem? (i:=154) rfl
  · exact List.mem_of_getElem? (i:=23) rfl
  · exact List.mem_of_getElem? (i:=106) rfl
  · exact List.mem_of_getElem? (i:=24) rfl
  · exact List.mem_of_getElem? (i:=107) rfl
  · exact List.mem_of_getElem? (i:=30) rfl
  · exact List.mem_of_getElem? (i:=122) rfl
  · exact List.mem_of_getElem? (i:=31) rfl
  · exact List.mem_of_getElem? (i:=123) rfl
  · exact List.mem_of_getElem? (i:=27) rfl
  · exact List.mem_of_getElem? (i:=116) rfl

def rightTag (c : Data) (p : Port) (r : Role) (h b : Bool) : Prop :=
  p.role = r ∧ p.represented = h ∧ p.highDouble = false ∧
  p.cat = c.cat ∧ p.reps = 1 ∧ p.offset = c.offset ∧ p.lower = b ∧
  p.coincidence = false ∧ p.alpha = c.alpha

theorem tags (s : Style) (o : Bool) :
    let c := s.data
    let m := s.diagram o
    rightTag c m.P.side.port .P c.flag (c.cat == 0) ∧
    rightTag c m.Dslot.side.port .D false (c.cat != 0) ∧
    rightTag c m.Q.side.port .Q true false := by
  cases s <;> cases o <;> exact ⟨by repeat' constructor,by repeat' constructor,by repeat' constructor⟩

theorem p_mem (s : Style) (o : Bool) (active : s.data.showP = true) :
    (s.diagram o).P ∈ (s.diagram o).record.ports := by
  cases s <;> cases o <;> first | contradiction | exact List.mem_of_getElem? (i:=0) rfl |
    exact List.mem_of_getElem? (i:=1) rfl

theorem d_mem (s : Style) (o : Bool) :
    (s.diagram o).Dslot ∈ (s.diagram o).record.ports := by
  cases s <;> cases o <;> first | exact List.mem_of_getElem? (i:=0) rfl |
    exact List.mem_of_getElem? (i:=1) rfl

theorem q_mem (s : Style) :
    (s.diagram true).Q ∈ (s.diagram true).record.ports := by
  cases s <;> first | exact List.mem_of_getElem? (i:=1) rfl |
    exact List.mem_of_getElem? (i:=2) rfl

theorem own_turn (s : Style) :
    let r := s.diagram true
    r.P.group ≠ r.Q.group ∧ r.Dslot.group ≠ r.Q.group := by
  cases s <;> decide +kernel

theorem free_turn (s : Style) :
    (s.diagram false).P.group ≠ (s.diagram false).Dslot.group := by
  cases s <;> decide +kernel

theorem charges (s : Style) (o : Bool) :
    let c := s.data
    let t := (s.diagram o).record.cost
    c.capacity o + 443 ≤ t.one + c.source + c.designation ∧
    2 * c.capacity o ≤ t.two + 2*(c.source + c.debit) := by
  cases s <;> cases o <;> decide +kernel

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired.member
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired.tags
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired.charges
