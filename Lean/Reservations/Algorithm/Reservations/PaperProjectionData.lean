import Reservations.PaperProjectionCore

noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

abbrev ProjectedCounts (hh : D.Distinct) (Z : D.Family) (N : J → Totals) : Prop :=
  ∃ P : D.Projection, (P.descend.scan hh).SlotCounts Z N

theorem from_projected (hh : D.Distinct) {Z : D.Family} {N : J → Totals}
    (v : Reimbursements Z N) (credit : CreditSupport v) (donor : DonorSupport v)
    (p : D.ProjectedCounts hh Z N) : ∃ (P : D.Projection) (Z : D.Family) (N : J → Totals)
    (v : Reimbursements Z N), CreditSupport v ∧ DonorSupport v ∧
      (P.descend.scan hh).SlotCounts Z N := by
  obtain ⟨P,h⟩ := p
  exact ⟨P,Z,N,v,credit,donor,h⟩

end Reservations.Selection.System

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Selection.System
open scoped Classical
set_option maxHeartbeats 1300000
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

theorem projection_data (span : Spans G Set.univ) (cut : A.Elementary f)
    (_del : A.basis.Deletable) (hh : o.system.Distinct) (Z : o.system.Family)
    (N : Owners A.basis f → Totals) (raw : SelectiveScan.RawCounts Z N) :
    o.system.ProjectedCounts hh Z N :=
  o.system.projection_of_graph (A.actual o span cut) hh
    (A.regular o span cut) o.earlier_generators Z N raw

theorem selection_of_raw (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable)
    (raw : ∃ (Z : o.system.Family) (N : Owners A.basis f → Totals)
      (v : Reimbursements Z N), CreditSupport v ∧ DonorSupport v ∧ SelectiveScan.RawCounts Z N) :
    o.system.SelectionData := by
  intro hh
  obtain ⟨Z,N,v,credit,donor,counts⟩ := raw
  exact o.system.from_projected hh v credit donor (A.projection_data o span cut del hh Z N counts)

end Reservations.Cover.CycleTree.Physical

