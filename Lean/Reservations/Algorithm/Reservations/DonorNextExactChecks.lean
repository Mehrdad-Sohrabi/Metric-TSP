import Reservations.DonorNextExactCatalog

/-! # §13. Position membership and prices of the upper cells -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.Index
open DonorTickets HigherOne
set_option maxHeartbeats 46000000
set_option maxRecDepth 24000

theorem member (s : Index) (o : Bool) :
    (s.sheet o).record ∈ Score.actual.rows s.label.col := by
  cases s <;> cases o
  · exact List.mem_of_getElem? (i:=16) rfl
  · exact List.mem_of_getElem? (i:=68) rfl
  · exact List.mem_of_getElem? (i:=3) rfl
  · exact List.mem_of_getElem? (i:=51) rfl
  · exact List.mem_of_getElem? (i:=14) rfl
  · exact List.mem_of_getElem? (i:=78) rfl
  · exact List.mem_of_getElem? (i:=8) rfl
  · exact List.mem_of_getElem? (i:=67) rfl
  · exact List.mem_of_getElem? (i:=19) rfl
  · exact List.mem_of_getElem? (i:=88) rfl
  · exact List.mem_of_getElem? (i:=7) rfl
  · exact List.mem_of_getElem? (i:=60) rfl
  · exact List.mem_of_getElem? (i:=0) rfl
  · exact List.mem_of_getElem? (i:=46) rfl
  · exact List.mem_of_getElem? (i:=2) rfl
  · exact List.mem_of_getElem? (i:=60) rfl
  · exact List.mem_of_getElem? (i:=1) rfl
  · exact List.mem_of_getElem? (i:=57) rfl
  · exact List.mem_of_getElem? (i:=3) rfl
  · exact List.mem_of_getElem? (i:=72) rfl
  · exact List.mem_of_getElem? (i:=19) rfl
  · exact List.mem_of_getElem? (i:=70) rfl
  · exact List.mem_of_getElem? (i:=6) rfl
  · exact List.mem_of_getElem? (i:=53) rfl
  · exact List.mem_of_getElem? (i:=17) rfl
  · exact List.mem_of_getElem? (i:=80) rfl
  · exact List.mem_of_getElem? (i:=11) rfl
  · exact List.mem_of_getElem? (i:=69) rfl
  · exact List.mem_of_getElem? (i:=22) rfl
  · exact List.mem_of_getElem? (i:=90) rfl
  · exact List.mem_of_getElem? (i:=15) rfl
  · exact List.mem_of_getElem? (i:=58) rfl
  · exact List.mem_of_getElem? (i:=2) rfl
  · exact List.mem_of_getElem? (i:=44) rfl
  · exact List.mem_of_getElem? (i:=13) rfl
  · exact List.mem_of_getElem? (i:=58) rfl
  · exact List.mem_of_getElem? (i:=7) rfl
  · exact List.mem_of_getElem? (i:=55) rfl
  · exact List.mem_of_getElem? (i:=18) rfl
  · exact List.mem_of_getElem? (i:=70) rfl
  · exact List.mem_of_getElem? (i:=18) rfl
  · exact List.mem_of_getElem? (i:=69) rfl
  · exact List.mem_of_getElem? (i:=5) rfl
  · exact List.mem_of_getElem? (i:=52) rfl
  · exact List.mem_of_getElem? (i:=16) rfl
  · exact List.mem_of_getElem? (i:=79) rfl
  · exact List.mem_of_getElem? (i:=10) rfl
  · exact List.mem_of_getElem? (i:=68) rfl
  · exact List.mem_of_getElem? (i:=21) rfl
  · exact List.mem_of_getElem? (i:=89) rfl
  · exact List.mem_of_getElem? (i:=26) rfl
  · exact List.mem_of_getElem? (i:=124) rfl
  · exact List.mem_of_getElem? (i:=13) rfl
  · exact List.mem_of_getElem? (i:=79) rfl
  · exact List.mem_of_getElem? (i:=17) rfl
  · exact List.mem_of_getElem? (i:=59) rfl
  · exact List.mem_of_getElem? (i:=4) rfl
  · exact List.mem_of_getElem? (i:=45) rfl
  · exact List.mem_of_getElem? (i:=15) rfl
  · exact List.mem_of_getElem? (i:=59) rfl
  · exact List.mem_of_getElem? (i:=9) rfl
  · exact List.mem_of_getElem? (i:=56) rfl
  · exact List.mem_of_getElem? (i:=20) rfl
  · exact List.mem_of_getElem? (i:=71) rfl
  · exact List.mem_of_getElem? (i:=27) rfl
  · exact List.mem_of_getElem? (i:=125) rfl
  · exact List.mem_of_getElem? (i:=14) rfl
  · exact List.mem_of_getElem? (i:=80) rfl
  · exact List.mem_of_getElem? (i:=25) rfl
  · exact List.mem_of_getElem? (i:=94) rfl
  · exact List.mem_of_getElem? (i:=12) rfl
  · exact List.mem_of_getElem? (i:=73) rfl
  · exact List.mem_of_getElem? (i:=34) rfl
  · exact List.mem_of_getElem? (i:=102) rfl
  · exact List.mem_of_getElem? (i:=32) rfl
  · exact List.mem_of_getElem? (i:=99) rfl
  · exact List.mem_of_getElem? (i:=35) rfl
  · exact List.mem_of_getElem? (i:=105) rfl

theorem upper (s : Index) (o : Bool) : (s.sheet o).upper ∈ (s.sheet o).record.ports := by
  cases s <;> cases o <;> exact List.mem_of_getElem? (i:=0) rfl

theorem lower (s : Index) (o : Bool) : (s.sheet o).lower ∈ (s.sheet o).record.ports := by
  cases s <;> cases o <;> exact List.mem_of_getElem? (i:=1) rfl

theorem complete (s : Index) : (s.sheet true).full ∈ (s.sheet true).record.ports := by
  cases s <;> exact List.mem_of_getElem? (i:=2) rfl

theorem distinct (s : Index) : (s.sheet false).upper.group ≠ (s.sheet false).lower.group := by
  cases s <;> decide +kernel

theorem turn (s : Index) :
    (s.sheet true).upper.group ≠ (s.sheet true).full.group ∧
    (s.sheet true).lower.group ≠ (s.sheet true).full.group := by
  cases s <;> decide +kernel

theorem tags (s : Index) (o : Bool) :
    let r := s.sheet o
    conforms r.upper.side.port s.label.off .R false false ∧
    conforms r.lower.side.port s.label.off .R false true ∧
    conforms r.full.side.port s.label.off .Q true false := by
  cases s <;> cases o <;> repeat' constructor

def Label.source (s : Label) : ℕ :=
  if s.col then if s.off = 130 then 400 else if s.off = 52 then 464 else 512
  else if s.off = 130 then 448 else 512

def Label.debit (s : Label) : ℕ := if s.off = 130 then 112 else if s.off = 52 then 35 else 0
def Label.name (s : Label) : ℕ := if s.col then 158 else 369

theorem charges (s : Index) (o : Bool) :
    let c := s.label
    let t := (s.sheet o).record.cost
    c.form.cap o + 443 ≤ t.one + c.source + c.name ∧
    2 * c.form.cap o ≤ t.two + 2*(c.source + c.debit) := by
  cases s <;> cases o <;> decide +kernel

theorem pays (s : Index) (o : Bool) :
    QSingle.Pays s.label.col (s.sheet o).full.side.port s.label.form.charge := by
  apply QSingle.pays
  cases s <;> cases o <;> decide +kernel

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.Index
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.Index.member
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.Index.pays
