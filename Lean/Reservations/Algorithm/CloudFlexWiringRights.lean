import CloudFlexWiringOffer
import Reservations.SiteExtraCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Choosing the farthest-site and supplemental low-site contacts

A site with either of these requests cannot also prescribe an
exposure witness. Consequently the source, timing, and extra-component
conditions of the contact plan persist for every feasible destination
chosen by the rational scan.
-/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Assembly Grid Laminar
open SmallCut Flex Assembly.SiteRequests Assembly.SiteRequests.Selection
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 7600

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {Z : SiteRequests L} {a : Fin L.m → ℝ}
    {A : ExtraAttachments L} {H : Z.Selection}

def farEligible (i : FarIndex a) (E : Adjacency d) : Prop :=
  E.parent = L.site i.val ∧ E.U = smallerEnd L i.val ∧ E.V ∈ (L.step i.val).C ∧
    E.V ∈ (L.localPlan (L.site i.val)).final

def extraEligible (i : A.Index) (E : Adjacency d) : Prop :=
  E.parent = L.site i.val.1 ∧ E.U = i.val.2 ∧
    E.V ∈ (L.localPlan (L.site i.val.1)).final

theorem far_available (ha : H.CompatibleFar a) (i : FarIndex a) :
    Available (farEligible i) (a i.val) := by
  obtain ⟨hp,hf,hg,h1,hl⟩ := farTarget_spec ha i
  have hu := L.removal_parent _ (smallerEnd_spec L i.val).1
  have hv := (L.avail i.val).sub ((L.step i.val).rest_sub ((L.avail i.val).C_sub hp))
  exact ⟨⟨_,_,_,hu,hv,hg⟩,⟨rfl,rfl,hp,hf⟩,le_min h1 hl⟩

theorem extra_available (hA : A.Valid H) (i : A.Index) :
    Available (extraEligible i) (A.out i.val.1 i.val.2) := by
  obtain ⟨hf,hg,hl⟩ := hA.dst_spec i
  have hu := L.removal_parent _ (hA.active _ _ (.inl i.property)).2
  have hr := (L.localPlan _).after _ (L.in_plan i.val.1) hf
  have hv := (L.avail i.val.1).sub ((L.step i.val.1).rest_sub hr)
  exact ⟨⟨_,_,_,hu,hv,hg⟩,⟨rfl,rfl,hf⟩,le_min (hA.bounds _ _).2.2.1 hl⟩

structure Destinations (A : ExtraAttachments L) (a : Fin L.m → ℝ) where
  far : FarIndex a → Piece (n+1)
  extra : A.Index → Piece (n+1)
  far_ok : ∀ i, far i ∈ (L.step i.val).C ∧ far i ∈ (L.localPlan (L.site i.val)).final ∧
    (L.site i.val).graph.Adj (smallerEnd L i.val) (far i) ∧
    a i.val ≤ min 1 ((L.site i.val).link (smallerEnd L i.val) (far i))
  extra_ok : ∀ i, extra i ∈ (L.localPlan (L.site i.val.1)).final ∧
    (L.site i.val.1).graph.Adj i.val.2 (extra i) ∧
    A.out i.val.1 i.val.2 ≤ min 1 ((L.site i.val.1).link i.val.2 (extra i))

theorem assign_supplement (ha : H.CompatibleFar a) (hA : A.Valid H)
    {U : FarIndex a → Demand} {V : A.Index → Demand}
    (hu : ∀ i, Offered (farEligible i) (a i.val) (U i))
    (hv : ∀ i, Offered (extraEligible i) (A.out i.val.1 i.val.2) (V i)) :
    ∃ W : Destinations A a,
      (∀ i, members (n+1) (assign (U i)).1 = smallerEnd L i.val ∧
        members (n+1) (assign (U i)).2 = W.far i) ∧
      (∀ i, members (n+1) (assign (V i)).1 = i.val.2 ∧
        members (n+1) (assign (V i)).2 = W.extra i) := by
  choose E hE eu ev ecap using fun i => (hu i).award (far_available ha i)
  choose F hF fu fv fcap using fun i => (hv i).award (extra_available hA i)
  refine ⟨⟨fun i => (E i).V,fun i => (F i).V,?_,?_⟩,
    fun i => ⟨(eu i).trans (hE i).2.1,ev i⟩,fun i => ⟨(fu i).trans (hF i).2.1,fv i⟩⟩
  · intro i
    obtain ⟨hp,hs,hc,hf⟩ := hE i
    refine ⟨hc,hf,?_⟩
    rw [← hp,← hs]
    exact ⟨(E i).adjacent,ecap i⟩
  · intro i
    obtain ⟨hp,hs,hf⟩ := hF i
    refine ⟨hf,?_⟩
    rw [← hp,← hs]
    have hc := fcap i
    rw [← hs] at hc
    exact ⟨(F i).adjacent,hc⟩

abbrev AllId (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L) :=
  (Z.Index ⊕ FarIndex a) ⊕ A.Index

def Destinations.plan (W : Destinations A a) (ha : H.CompatibleFar a) (hA : A.Valid H) :
    ContactPlan L (AllId Z a A) where
  owner := (hA.extended ha).owner
  source := (hA.extended ha).source
  target := Sum.elim (Sum.elim H.plan.target W.far) W.extra
  extra := (hA.extended ha).extra
  removed := (hA.extended ha).removed
  regular := (hA.extended ha).regular
  remaining := by
    rintro ((i|i)|i)
    · exact H.plan.remaining i
    · exact (L.avail i.val).C_sub (W.far_ok i).1
    exact (L.localPlan _).after _ (L.in_plan i.val.1) (W.extra_ok i).1
  adj := by
    rintro ((i|i)|i)
    · exact H.plan.adj i
    · exact (W.far_ok i).2.2.1
    exact (W.extra_ok i).2.1
  separate := by
    rintro (i|i) (j|j) hi he hu
    · rcases i with i|i
      · rcases j with j|j
        · exact congrArg (Sum.inl ∘ Sum.inl) (H.plan.separate i j hi he hu)
        exact ((disjoint_far ha i j he).2 hi).elim
      exact False.elim hi
    · exact ((hA.old_apart ha i j he).2 hi).elim
    · exact False.elim hi
    exact False.elim hi

end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.assign_supplement
#print axioms Reservations.Paper.Attach.Destinations.plan
