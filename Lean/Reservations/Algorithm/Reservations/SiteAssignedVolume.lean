import Reservations.SiteWitnessTree
import Reservations.SiteHeadAmounts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reimbursement of actual prescribed directions by removed-child volumes -/
noncomputable section
namespace Reservations.Assembly.SiteRequests
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {Z : SiteRequests L} {C : ChildTrees D}

namespace Selection
variable (H : Z.Selection)

def fromEnd (i : Fin L.m) (U : Piece (n+1)) : Finset (Z.At i) :=
  univ.filter fun j => (H.A ⟨i,j⟩).U = U

def outgoing (i : Fin L.m) (U : Piece (n+1)) :=
  ∑ j ∈ H.fromEnd i U, Z.mass ⟨i,j⟩

theorem outgoing_paid (E : H.plan.Placed C) (i : Fin L.m) (U : Piece (n+1)) :
    H.outgoing i U ≤ HeadSite.outgoingCredit C L (L.site i) U := by
  let pick : Z.At i → ↥(C.tree (L.site i)) := fun j => E.pick ⟨i,j⟩
  let V := fun j : Z.At i => (H.A ⟨i,j⟩).V
  have source (j) (hj : j ∈ H.fromEnd i U) : (H.A ⟨i,j⟩).U = U := (mem_filter.mp hj).2
  apply HeadSite.outgoing_le C L (L.site i) U (H.fromEnd i U) pick V (fun j => Z.mass ⟨i,j⟩)
  · intro a _ b _ hab
    have he : E.edge ⟨i,a⟩ = E.edge ⟨i,b⟩ :=
      congrArg (fun e : ↥(C.tree (L.site i)) => (⟨L.site i,e⟩ : C.Edge)) hab
    exact eq_of_heq (Sigma.mk.inj (E.edge_injective he)).2
  · intro j hj
    let A := C.adj (L.site i) (pick j)
    have he : s(A.U,A.V) = s((H.A ⟨i,j⟩).U,V j) := E.realized ⟨i,j⟩
    rw [source j hj] at he
    exact (Sym2.eq_iff.mp he).imp_right And.symm
  · exact fun j _ => (H.link_bound ⟨i,j⟩).1
  · intro j hj
    rw [← source j hj]
    exact (H.link_bound ⟨i,j⟩).2
  · exact fun j _ => (H.valid ⟨i,j⟩).2.2.1

theorem outgoing_nn (i : Fin L.m) (U : Piece (n+1)) : 0 ≤ H.outgoing i U :=
  sum_nonneg fun _ _ => (Z.mass_pos _).le

theorem assigned_le (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    Z.pool i U ≤ H.outgoing i U := by
  rcases le_or_gt (Z.pool i U) 0 with hh|hh
  · exact hh.trans (H.outgoing_nn i U)
  let j : Z.At i := ⟨some U,hu,hh⟩
  have hj : j ∈ H.fromEnd i U := mem_filter.mpr
    ⟨mem_univ _,((H.valid ⟨i,j⟩).2.2.2.1 U rfl).1⟩
  exact single_le_sum (f := fun k : Z.At i => Z.mass ⟨i,k⟩)
    (fun _ _ => (Z.mass_pos _).le) hj

theorem outgoing_total (i : Fin L.m) :
    H.outgoing i (L.U i) + H.outgoing i (L.V i) = ∑ j : Z.At i, Z.mass ⟨i,j⟩ := by
  unfold outgoing fromEnd
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hn : L.U i ≠ L.V i := (L.avail i).adj.ne
  have he : (H.A ⟨i,j⟩).U = L.U i ∨ (H.A ⟨i,j⟩).U = L.V i :=
    (mem_insert.mp (H.valid ⟨i,j⟩).2.1).imp_right mem_singleton.mp
  rcases he with h|h
  · rw [ite_eq_left h,ite_eq_right (h ▸ hn : (H.A ⟨i,j⟩).U ≠ L.V i),add_zero]
  · rw [ite_eq_right (h ▸ hn.symm : (H.A ⟨i,j⟩).U ≠ L.U i),ite_eq_left h,zero_add]

end Selection
end Reservations.Assembly.SiteRequests
