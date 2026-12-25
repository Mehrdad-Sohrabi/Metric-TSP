import Reservations.SiteTimeline
import Reservations.SiteWitnessTree
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# One reverse completion for every prescribed pool and the block trees

At each removal step, the covering tree spans every remaining component
internally. In particular any cut avoiding the edges of the remaining
tree must place all of the principal component on the same side.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule Bands.Residual Paths.Graphic SimpleGraph
set_option maxHeartbeats 2500000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  (L : D.Schedules hx) (C : ChildTrees D)

def ReverseCover : Prop :=
  ∀ R, (L.localPlan R).respectsDeletion (C.tree R)

namespace ContactPlan
variable {L} {I : Type} [Fintype I] (P : ContactPlan L I)

theorem regional_reverse (R : D.Region) (B : (L.localPlan R).BlockTrees) :
    ∃ E : Completion B, (L.localPlan R).respectsDeletion E.edges ∧
      ∃ f : P.regional R → ↥E.edges, Function.Injective f ∧ ∀ i,
      Sym2.map R.childAt (f i).val = s(P.source i.val,P.target i.val) := by
  obtain ⟨cts,he⟩ := P.regional_contacts R
  obtain ⟨E,hrev,hE⟩ := cts.chronological B
  exact ⟨E,hrev,fun i => ⟨cts.link i,(mem_sdiff.mp (hE i)).1⟩,
    fun _ _ hf => cts.link_injective (congrArg Subtype.val hf),he⟩

theorem reverse_covering (B : ∀ R, (L.localPlan R).BlockTrees) :
    ∃ C : ChildTrees D, ReverseCover L C ∧
      (∀ R, (L.localPlan R).liftEdges (B R).all ⊆ C.tree R) ∧ Nonempty (P.Placed C) := by
  choose E hE using fun R => P.regional_reverse R (B R)
  choose f hf he using fun R => (hE R).2
  let C : ChildTrees D := ⟨fun R => (E R).edges,fun R => (E R).full⟩
  refine ⟨C,fun R => (hE R).1,fun R => (E R).keeps,⟨⟨fun i => f _ ⟨i,rfl⟩,?_,?_⟩⟩⟩
  · have inj (R S : D.Region) (i : P.regional R) (j : P.regional S)
        (h : (⟨R,f R i⟩ : C.Edge) = ⟨S,f S j⟩) : i.val = j.val := by
      obtain ⟨rfl,h'⟩ := Sigma.mk.inj h
      exact congrArg Subtype.val (hf R (eq_of_heq h'))
    exact fun i j h => inj _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ h
  · intro i
    let R := L.site (P.owner i)
    let e : ↥(C.tree R) := f R ⟨i,rfl⟩
    exact (congrArg (Sym2.map R.childAt) (C.ends_mk R e)).trans (he R ⟨i,rfl⟩)

end ContactPlan

namespace ReverseCover
variable {L C} (H : ReverseCover L C)
include H in
theorem connected {R : D.Region} {s : Bands.Region.Step n} (hs : s ∈ (L.localPlan R).steps)
    {u v : Fin R.children.card} (hu : R.childAt u ∈ s.C) (hv : R.childAt v ∈ s.C) :
    (edgeGraph (C.tree R ∩ R.afterEdges s)).Reachable u v := by
  have hp := ((L.localPlan R).selected _ hs).toAvailable.principal
  rw [Bands.Region.Step.cluster_at hp hu] at hv
  exact (L.localPlan R).internal_reach (H R) hs (mem_cluster.mp hv).2

include H in
theorem principal_uniform {R : D.Region} {s : Bands.Region.Step n} (hs : s ∈ (L.localPlan R).steps)
    (side : Piece n → Prop)
    (hcut : ∀ u v, s(u,v) ∈ C.tree R → R.childAt u ∈ s.rest → R.childAt v ∈ s.rest →
      (side (R.childAt u) ↔ side (R.childAt v)))
    {U V : Piece n} (hu : U ∈ s.C) (hv : V ∈ s.C) : side U ↔ side V := by
  have h := ((L.localPlan R).selected _ hs).toAvailable
  obtain ⟨u,rfl⟩ := R.childAt_onto (h.sub (s.rest_sub (h.C_sub hu)))
  obtain ⟨v,rfl⟩ := R.childAt_onto (h.sub (s.rest_sub (h.C_sub hv)))
  refine Bands.propagate_reachable (H.connected hs hu hv)
    (fun v => side (R.childAt u) ↔ side (R.childAt v)) Iff.rfl ?_
  intro a b ha hab
  obtain ⟨he,hr⟩ := mem_inter.mp (edgeGraph_adj.mp hab).1
  obtain ⟨_,h1,h2⟩ := R.afterEdges_mk.mp hr
  exact ha.trans (hcut a b he h1 h2)

end ReverseCover
end Reservations.Assembly

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2300000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {p : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}

theorem reverse_witness_cover (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (F : Grid.Blocks L) :
    ∃ (H : (fundedRequests L p q t l w).Selection) (C : ChildTrees D),
      ReverseCover L C ∧ (∀ R, (F.optimized R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ a ∈ E.credited, CreditEdge C L a) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      ∀ j, ExactDirection (E.paidAdj j) ((fundedRequests L p q t l w).mass j) (H.portion j) := by
  obtain ⟨H⟩ := funded_selection full hp hq ht hl hw
  obtain ⟨C,hr,hc,⟨E⟩⟩ := H.plan.reverse_covering F.optimized
  exact ⟨H,C,hr,hc,E,E.credited_valid,H.fixed_eq E,H.actual_portion E⟩

end Reservations.Assembly
