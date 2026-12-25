import Reservations.DonorNextHighDoublePaid

/-! # §13. The two alternative high double records with full conditional tariff -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighDouble
open DoubleSheet
inductive Alternative where
  | full | short

namespace Alternative

def table : Alternative → DoubleSheet
  | .full => ⟨⟨⟨1514,2656⟩,[⟨0,Absent.g138⟩,⟨0,Absent.g158⟩,⟨1,Absent.g83⟩,⟨1,Absent.g84⟩,
      ⟨2,Absent.g138⟩,⟨2,Absent.g158⟩]⟩,
      ⟨0,Absent.g138⟩,⟨0,Absent.g158⟩,⟨2,Absent.g138⟩,⟨2,Absent.g158⟩,⟨1,Absent.g83⟩⟩
  | .short => ⟨⟨⟨1741,2780⟩,[⟨0,Present.g134⟩,⟨0,Present.g150⟩,⟨1,Present.g73⟩,⟨1,Present.g74⟩,
      ⟨2,Present.g134⟩,⟨2,Present.g150⟩]⟩,
      ⟨0,Present.g134⟩,⟨0,Present.g150⟩,⟨2,Present.g134⟩,⟨2,Present.g150⟩,⟨1,Present.g73⟩⟩

def baseForm : Alternative → DoubleSheet.Form
  | .full => .highFull
  | .short => .highShort

theorem member (a : Alternative) : a.table.record ∈ Score.actual.rows a.baseForm.info.col := by
  cases a
  · exact List.mem_of_getElem? (i:=117) rfl
  exact List.mem_of_getElem? (i:=176) rfl

theorem positions (a : Alternative) : a.table.Positions := by
  cases a <;> constructor <;>
    first | exact ⟨List.mem_of_getElem? (i:=0) rfl,List.mem_of_getElem? (i:=1) rfl⟩ |
      exact ⟨List.mem_of_getElem? (i:=4) rfl,List.mem_of_getElem? (i:=5) rfl⟩ |
      exact List.mem_of_getElem? (i:=2) rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem tags (a : Alternative) :
    let c := a.baseForm.info
    let r := a.table
    conforms r.upper.side.port c.cat c.off .R false false ∧
    conforms r.lower.side.port c.cat c.off .R false true ∧
    conforms r.upper'.side.port c.cat c.off .R false false ∧
    conforms r.lower'.side.port c.cat c.off .R false true ∧
    conforms r.full.side.port c.cat c.off .Q true false := by
  cases a <;> repeat' constructor

theorem payment (a : Alternative) :
    QSingle.Pays a.baseForm.info.col a.table.full.side.port 1096 := by
  apply QSingle.pays
  cases a <;> decide +kernel

variable {a : Alternative} {B : ResidualPair D (row p)} (tw : twice D (row p))
    (o : DoubleSheet.Oriented p B) (agree : which p = a.baseForm)
include reg hh tw agree

include o in
theorem labels : Labels p B a.table := by
  obtain ⟨_,cat,off,_⟩ := data reg hh tw
  rw [agree] at cat off
  obtain ⟨up,dn,up',dn',fq⟩ := a.tags
  have t : B.t ≠ B.k := fun e => B.tk.ne (congrArg D.ht e)
  have z : B.z ≠ B.k := fun e => B.zk.ne (congrArg D.ht e)
  have no : p.i ≠ B.t := by
    intro h
    have f := o.left.mpr h
    rw [agree] at f
    cases a <;> contradiction
  exact ⟨ordinary_match reg hh tw cat off up o.top no t (decide_eq_false B.tk.not_gt).symm,
    ordinary_match reg hh tw cat off dn no o.top t.symm (decide_eq_true B.tk).symm,
    ordinary_match reg hh tw cat off up' o.top o.right z (decide_eq_false B.zk.not_gt).symm,
    ordinary_match reg hh tw cat off dn' o.right o.top z.symm (decide_eq_true B.zk).symm,
    complete_match reg hh tw cat off fq⟩

include o in
theorem realize {n : ℕ} (bill : Affordable p n a.table.record) :
    Realizes p n ((a.table.plan B).menu) := by
  have m := a.member
  rw [←agree,(data reg hh tw).1] at m
  exact (valid hh tw a.positions (labels reg hh tw o agree) m bill).realizes hh

theorem rated (B : ResidualPair D (row p)) :
    Rate p ((a.table.plan B).menu) 1096 := by
  intro i b owner witness
  rw [q_lookup hh B _ owner witness,←(data reg hh tw).1,agree]
  exact a.payment

end Alternative
end HighDouble

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighDouble.Alternative.realize
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighDouble.Alternative.rated
