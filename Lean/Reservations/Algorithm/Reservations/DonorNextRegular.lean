import Reservations.DonorNextLevels

/-! # §13. Restrictions for two ordinary incidences -/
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


/-- The two slots of the representation seen at a regular incidence have
different indices, both distinct from the singleton index. -/
structure Ordinary (p : D.SinglePair j) (q : D.SinglePair k) (i : J) : Prop where
  left : p.i ≠ i
  right : q.i ≠ i
  apart : p.i ≠ q.i

theorem Ordinary.flip (o : Ordinary p q i) : Ordinary q p i :=
  ⟨o.right,o.left,o.apart.symm⟩

namespace Edge
variable (a : Edge p q i b) (o : Ordinary p q i)
include a o

theorem regular_order :
    D.Top (max (D.ht q.i) (D.ht i)) (row p) := by
  have ne : D.ht q.i ≠ D.ht i := fun e => o.right (D.inj e)
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [max_eq_right lt.le]
    exact D.repr_top _ _ lt (a.left.trans (add_comm _ _))
  rw [max_eq_left gt.le]
  exact D.repr_top _ _ gt a.left

include reg hh
theorem regular_main : D.ht p.i ≤ D.height (D.mark p.k) := by
  by_contra! lt
  have eq := D.unique_top (a.regular_order o) (main_order reg hh lt)
  rcases le_total (D.ht q.i) (D.ht i) with le|ge
  · rw [max_eq_right le] at eq
    exact o.left (D.inj eq.symm)
  rw [max_eq_left ge] at eq
  exact o.apart (D.inj eq.symm)

theorem regular_flip (lo : low p) :
    D.ht i < D.ht q.i ↔ high q := by
  constructor
  · intro lt
    have eq := D.unique_top (a.regular_order o) (low_exact reg hh lo)
    rw [max_eq_left lt.le,a.same] at eq
    exact eq.symm
  intro h
  exact (a.flip.high_other_lower reg hh h o.left).2

omit reg o in
theorem twice_lower_represented (lt : D.ht i < D.ht q.i) (tw : twice D (row p)) :
    D.Represented (D.mark q.i) := by
  obtain ⟨s,r⟩ := tw
  obtain ⟨t,d,h,u⟩ := r (!q.b)
  have same := D.inj (D.unique_top (D.repr_top _ _ h u) (D.repr_top _ _ lt a.left))
  subst s
  have e : D.mark q.i = D.value i b + D.value t d := by
    rw [←D.partner q.i q.b,← cancel_left a.left,←cancel_left u,add_add_add_comm,
      double_zero,zero_add]
  have ne : i ≠ t := by
    intro eq
    subst t
    by_cases he : d = b
    · exact hh.nz q.i (by rw [e,he,double_zero])
    rw [bool_neP he,D.partner] at e
    exact lt.ne (congrArg D.ht (hh.inj e).symm)
  exact e.symm ▸ D.repr_pair (fun v => ne (D.inj v)) b d

theorem regular_offset (lt : D.ht i < D.ht q.i) (tw : twice D (row p)) :
    D.ht q.i ≤ D.height (D.mark q.k) ∧ D.Represented (D.mark q.i) :=
  ⟨a.flip.regular_main reg hh o.flip, a.twice_lower_represented hh lt tw⟩

end Edge

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.regular_flip
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.regular_offset
