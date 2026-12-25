import Reservations.QSingleGrid

/-! # §13. A uniform tariff over all represented P incidences -/
namespace Reservations.Selection.System.Transfer.QSingle
open DonorTickets

def Pays (I : Bool) (Q : Port) (n : ℕ) : Prop :=
  ∀ P ∈ checkedColumns.ports I, P.role = .P → P.represented = true →
    n ≤ P.weight Q ∧ n ≤ Q.weight P

def testPrice (I : Bool) (Q : Port) (n : ℕ) : Bool :=
  ((checkedColumns.ports I).filter PartnerCharge.roleP).all fun P =>
    decide (n ≤ P.weight Q) && decide (n ≤ Q.weight P)

theorem pays {I : Bool} {Q : Port} {n : ℕ} (h : testPrice I Q n = true) : Pays I Q n := by
  intro P m a b
  have v := List.all_eq_true.mp h P (List.mem_filter.mpr ⟨m,by
    simp [PartnerCharge.roleP,a,b,show (Role.P == Role.P) = true by rfl]⟩)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using v
end Reservations.Selection.System.Transfer.QSingle
