import Reservations.DonorNextDoubleGeometry

/-! # §13. All actual double incidences have their prescribed role and offset -/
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


namespace DoubleSheet
variable {B : ResidualPair D (row p)}
include reg hh

theorem labels (tw : twice D (row p)) (o : Oriented p B) :
    Labels p B (which p).table := by
  obtain ⟨_,cat,off,isFlag⟩ := data reg hh tw
  obtain ⟨upper,lower,upper',lower',full,_⟩ := (which p).tags
  have t : B.t ≠ B.k := fun e => B.tk.ne (congrArg D.ht e)
  have z : B.z ≠ B.k := fun e => B.zk.ne (congrArg D.ht e)
  have apos := o.top
  refine ⟨?_,?_,?_,?_,complete_match reg hh tw cat off full⟩
  · apply good reg hh tw cat off (l:=false)
    · by_cases mate : (which p).info.mate = true
      · have same := o.left.mp mate
        rw [role,ite_eq_right t,ite_eq_right apos,ite_eq_left same,ite_eq_right t,ite_eq_right apos]
        rwa [ite_eq_left mate] at upper
      have other := mt o.left.mpr mate
      rw [role,ite_eq_right t,ite_eq_right apos,ite_eq_right other,ite_eq_right t,ite_eq_right apos]
      rwa [ite_eq_right mate] at upper
    intro _
    exact (decide_eq_false B.tk.not_gt).symm
  · apply good reg hh tw cat off (l:=true)
    · by_cases mate : (which p).info.mate = true
      · have same := o.left.mp mate
        rw [role,ite_eq_right t.symm,ite_eq_left same,ite_eq_right t.symm,ite_eq_left same]
        rw [ite_eq_left mate,mate,Bool.true_and,isFlag mate] at lower
        exact lower
      have other := mt o.left.mpr mate
      rw [role,ite_eq_right t.symm,ite_eq_right other,ite_eq_right apos,ite_eq_right t.symm,ite_eq_right other]
      rw [ite_eq_right mate,Bool.eq_false_iff.mpr mate,Bool.false_and] at lower
      exact lower
    intro _
    exact (decide_eq_true B.tk).symm
  · exact ordinary_match reg hh tw cat off upper' apos o.right z (decide_eq_false B.zk.not_gt).symm
  exact ordinary_match reg hh tw cat off lower' o.right apos z.symm (decide_eq_true B.zk).symm

theorem realizes {n : ℕ} (tw : twice D (row p)) (o : Oriented p B)
    (bill : Affordable p n (which p).table.record) :
    Realizes p n (((which p).table.plan B).menu) := by
  have m := (which p).member
  rw [(data reg hh tw).1] at m
  exact (valid hh tw (which p).positions (labels reg hh tw o) m bill).realizes hh

end DoubleSheet

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.realizes
