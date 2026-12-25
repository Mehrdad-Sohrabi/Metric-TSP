import Reservations.PrimaryLocalResidual
import Reservations.PrimaryLocalIncidence
import Reservations.TransferPathGeometry
import Reservations.PrimaryLocalLimits
import Reservations.TransferPending
import Reservations.PrimaryLocalComplete
import Reservations.PanelTransfer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Using the proved primary counts in the assigned diagrams

No raw count or exceptional-record proof needs to be provided.
All positive-row source estimates are proved on the allocated plan.
The open checks concern the two flows and their incidence budgets.
-/
noncomputable section
namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Selection.System Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)
    (span : Spans G Set.univ) (cut : A.Elementary f) (del : A.basis.Deletable)

def ScheduleAt (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) : Prop :=
  let reg := A.regular o span cut
  let hh := A.system_distinct o del cut
  let law := A.childLaw o span cut del
  let Z : o.system.Family := fun j => Classical.choice (o.system.has_profile hh j)
  let cert := primary_certified reg hh (o.child_restriction law) Z
  TwoFlows.LocalTests Z (Classical.choose cert)

theorem marked_of_schedule (h : A.ScheduleAt o span cut del) :
    A.MarkedAllocation o span cut del := by
  let reg := A.regular o span cut
  let hh := A.system_distinct o del cut
  let law := A.childLaw o span cut del
  let Z : o.system.Family := fun j => Classical.choice (o.system.has_profile hh j)
  have cert := primary_certified reg hh (o.child_restriction law) Z
  let a := Classical.choice (A.singleton_tickets o span cut del)
  let raw := Classical.choose cert
  have p : PrimaryRecords Z raw := (Classical.choose_spec cert).1
  have funded := TwoFlows.funded Z raw reg hh (o.top_exclusion law reg hh)
    (FixedShares.pathFacts reg hh (A.actual o span cut) Z)
    (TwoFlows.incidence reg hh (A.actual o span cut) (o.top_exclusion law reg hh)
      (Classical.choose_spec cert).2 h)
  obtain ⟨S,lim⟩ := FixedShares.Funded.route funded
  refine ⟨S,raw,p,lim,?_⟩
  let u := o.scheduled law reg hh S lim
  have read := o.state_control law reg hh S lim
  let load := o.local_loads law reg hh S p lim
  let pay := u.load_budget a reg hh load
  exact Transfer.pending reg hh (u.state_plan a reg hh read pay)
    (Allocation.full_demand reg hh pay) (Allocation.assigned_singletons reg hh pay)
    (Allocation.tickets reg hh pay) (Allocation.triangles reg hh pay)
    (o.top_exclusion law reg hh) (Allocation.pair_funding reg hh pay)
    (fun j p hp _ _ _ _ _ _ => o.no_triple_paired law hh p hp) rfl p

end Reservations.Cover.CycleTree.Physical

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}

def ScheduleChecks (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M) (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    ∀ span : Spans M.groups Set.univ, Fintype.card I + 1 = n →
    ∀ (del : A.basis.Deletable) (cut : A.Elementary s),
    ∀ o : CycleTree.Order A.basis s (D.index m r),
      A.ScheduleAt o span cut del


omit [Fintype P] [(p : P) → Fintype (V p)] in
theorem projAt_of_schedule (lam : D.Nested) (h : D.ScheduleChecks c) : D.ProjAt c := by
  apply D.projAt_of_transfers lam
  intro x take M m r s A feasible bound span size del cut o
  exact A.transfers_of_marked o span cut del (A.marked_of_schedule o span cut del
    (h M m r s feasible bound span size del cut o))

end Reservations.Purchase.Offer.Diagram
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 5500000

def ScheduleConstruction : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (hc : IsMetric c) (C : ChildTrees (ProjectionBound.band c x s hs))
    {K : Finset (Label (n+1))} (ht : IsKruskal (-c) K) (hn : 2 ≤ n+1)
    (z : ℚ), (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (assignedDiagram hc C ht hn z).ScheduleChecks c


theorem signed_of_schedule (h : ScheduleConstruction) : SignedConstruction := by
  intro n c x s hs hc C K ht hn z hz
  exact Purchase.Offer.Diagram.projAt_of_schedule _
    (diagramWith_nested (Nat.succ_pos n) (Fin.last n) _ _ hn ht hc) (h hc C ht hn z hz)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.signed_of_schedule
