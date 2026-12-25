import Reservations.EventCover

/-!
# Reduction to graph charges and reimbursements

The remaining quantities concern the uniform scan, small configurations
in the cographic graph and transfers between adjacent panels. Neither
free real slot payments nor a signed projection inequality need to be
supplied to this reduction.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1100000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

def LocalAllocation :=
  ∃ (Z : D.Family) (v : Statements Z), PairSupport Z v ∧ EventCover v

theorem shifts_of_allocation (reg : D.Regular) (hh : D.Distinct) (rest : D.ChildRestriction)
    (h : D.LocalAllocation) : D.ShiftTarget := by
  obtain ⟨Z,v,sup,covered⟩ := h
  apply shifts_of_settlement Z v reg hh
  intro w
  let f := settled Z v w
  have mono : Pointwise (firm Z v) f := firm_le Z v w
  refine ⟨settlement_size Z v reg hh w,?_,(pair_supported Z v reg hh rest sup).increase mono,?_⟩
  · intro x s j i b a act ha hn he hi hx hb
    exact (covered.mixed reg hh x s j i b a act ha hn he hi hx hb).trans
      (add_le_add (add_le_add (mono _ _ _ _) (mono _ _ _ _)) (mono _ _ _ _))
  · intro x s j i k l b c e act ab ac bc eq hi hk hl he
    exact (covered.five reg hh x s j i k l b c e act ab ac bc eq hi hk hl he).trans
      (add_le_add (add_le_add (add_le_add (add_le_add
         (mono _ _ _ _) (mono _ _ _ _)) (mono _ _ _ _)) (mono _ _ _ _)) (mono _ _ _ _))

theorem first_of_allocation [Fintype I] (reg : D.Regular) (hh : D.Distinct)
    (rest : D.ChildRestriction) (h : D.LocalAllocation) : D.FirstTarget :=
  first_of_shifts hh reg (D.shifts_of_allocation reg hh rest h)

end Reservations.Selection.System
#print axioms Reservations.Selection.System.first_of_allocation
