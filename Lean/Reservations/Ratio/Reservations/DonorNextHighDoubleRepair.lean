import Reservations.DonorNextHighDoubleOption

/-! # §13. Every high double owner has a physical sheet at its conditional charge -/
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
variable (tw : twice D (row p)) (hi : high p) (hp : Z j = .single p) (pick : Pick Z p (raw j))

include tw hi hp pick

theorem full_price (key : which p = Alternative.full.baseForm) (notMax : raw j ≠ 2016) :
    Affordable p (Paired.current Z raw p) Alternative.full.table.record := by
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  have off : ¬low p := eq.not_gt
  have absent : ¬D.Represented (D.mark p.k) := by
    intro yes
    rw [which,ite_eq_right off,ite_eq_left yes] at key
    split_ifs at key <;> contradiction
  have present : D.Represented (D.mark p.i) := by
    by_contra no
    rw [which,ite_eq_right off,ite_eq_right absent,ite_eq_right no] at key
    contradiction
  rw [changed_count hp tw eq.ge (fun t => eq.not_gt t.1)]
  have a := (cat_five tw.repr).mpr hi
  have price : Alternative.full.table.record.cost = ⟨1514,2656⟩ := rfl
  unfold Affordable
  rw [price]
  have cap := (pick.high tw hi).grid
  rcases cap with lt|v|v|v
  · have small : (raw j:ℝ) ≤ 1920 := by exact_mod_cast lt
    have t : raw j ≠ 1952 := by omega
    have u : raw j ≠ 1984 := by omega
    norm_num [base,a,TwoFlows.rho,designation,debit,eq,absent,present,tw.repr,sourceTarget,
      tw,targets,t,u,notMax]
    constructor <;> linarith only [small]
  · rw [v]
    norm_num [base,a,TwoFlows.rho,designation,debit,eq,absent,present,tw.repr,sourceTarget,tw,targets]
  · rw [v]
    norm_num [base,a,TwoFlows.rho,designation,debit,eq,absent,present,tw.repr,sourceTarget,tw,targets]
  exact (notMax v).elim

include reg hh

theorem repair (need : needs p (raw j)) :
    ∃ m, Realizes p (Paired.current Z raw p) m ∧ Rate p m (tariff (raw j)) := by
  obtain ⟨B,o⟩ := orientation reg hh tw
  obtain ⟨ex,k⟩ := need
  rw [tariff,ite_eq_right ex]
  rcases k with sh|full
  · have key : which p = Alternative.short.baseForm := sh
    have bill := high_charge reg hh tw hi hp pick
    have eq : (which p).table.record.cost = Alternative.short.table.record.cost := by rw [sh];rfl
    unfold Affordable at bill
    rw [eq] at bill
    exact ⟨_,Alternative.realize reg hh tw o key bill,Alternative.rated reg hh tw key B⟩
  have key : which p = Alternative.full.baseForm := full
  exact ⟨_,Alternative.realize reg hh tw o key (full_price tw hi hp pick key ex),
    Alternative.rated reg hh tw key B⟩

theorem exists_charged :
    ∃ m, Realizes p (Paired.current Z raw p) m ∧ Rate p m (tariff (raw j)) := by
  by_cases need : needs p (raw j)
  · exact repair reg hh tw hi hp pick need
  obtain ⟨m,f⟩ := fit_exact_exists reg hh hp tw.repr pick
  exact ⟨m,f.localRow,f.high_rate reg hh hi tw need⟩
end HighDouble

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighDouble.exists_charged
