import Reservations.SitePairTimeline
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Simultaneous reverse completion preserving the available mate links
-/
noncomputable section
namespace Reservations.Assembly.ContactPlan
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule Bands.Residual Paths.Graphic SimpleGraph
set_option maxHeartbeats 2800000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {I : Type} (P : ContactPlan L I)

def onlyOne (k : Fin L.m) := ∀ i j, P.owner i = k → P.owner j = k → i = j

theorem timed_regional_contacts (R : D.Region) :
    ∃ cts : (L.localPlan R).TimedContacts (P.regional R),
      ∀ i, cts.whenAt i = L.step (P.owner i.val) ∧
      Sym2.map R.childAt (cts.link i) = s(P.source i.val,P.target i.val) := by
  have src (i : P.regional R) : P.source i.val ∈ R.children := by
    have hh := L.removal_parent _ (P.removed i.val)
    rwa [i.property] at hh
  have dst (i : P.regional R) : P.target i.val ∈ R.children := by
    have hh := (L.avail _).sub ((L.step _).rest_sub (P.remaining i.val))
    rwa [i.property] at hh
  choose u hu using fun i => R.childAt_onto (src i)
  choose v hv using fun i => R.childAt_onto (dst i)
  have same (i j : P.regional R) (h : L.step (P.owner i.val) = L.step (P.owner j.val)) :
      P.owner i.val = P.owner j.val :=
    L.same_step (i.property.trans j.property.symm) h
  refine ⟨⟨fun i => L.step (P.owner i.val),u,v,fun i => P.extra i.val,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i
    have h := L.in_plan (P.owner i.val)
    rwa [i.property] at h
  · intro i
    rw [hu]
    exact P.removed i.val
  · intro i
    rw [hv]
    exact P.remaining i.val
  · intro i
    rw [R.mem_fullEdges,hu,hv]
    have hh := P.adj i.val
    rwa [i.property] at hh
  · intro i j hi hj he hy
    refine Subtype.ext (P.regular i.val j.val hi hj (same i j he) ?_)
    rw [← hu i,← hu j,hy]
  · intro i j hi he hy
    refine Subtype.ext (P.separate i.val j.val hi (same i j he) ?_)
    rw [i.property,← hv j,← hv i]
    exact hy
  · intro i
    refine ⟨rfl,?_⟩
    change Sym2.map R.childAt s(u i,v i) = _
    rw [Sym2.map_mk,hu,hv]

variable [Fintype I]

theorem regional_mates (R : D.Region) (B : (L.localPlan R).BlockTrees) :
    ∃ E : Completion B, (L.localPlan R).respectsDeletion E.edges ∧
      (∀ k, L.site k = R → P.onlyOne k →
        ∃ e ∈ E.edges, Sym2.map R.childAt e = s((L.step k).U,(L.step k).V)) ∧
      ∃ f : P.regional R → ↥E.edges, Function.Injective f ∧ ∀ i,
      Sym2.map R.childAt (f i).val = s(P.source i.val,P.target i.val) := by
  obtain ⟨cts,he⟩ := P.timed_regional_contacts R
  obtain ⟨E,hrev,hE,hm⟩ := cts.mates_chronological B
  refine ⟨E,hrev,?_,fun i => ⟨cts.link i,(mem_sdiff.mp (hE i)).1⟩,
    fun _ _ hf => cts.link_injective (congrArg Subtype.val hf),fun i => (he i).2⟩
  intro k hk ho
  have hs := L.in_plan k
  rw [hk] at hs
  refine hm _ hs (fun i j hi hj => ?_)
  have h (i : P.regional R) (hi : cts.whenAt i = L.step k) : P.owner i.val = k :=
    L.same_step (i.property.trans hk.symm) ((he i).1.symm.trans hi)
  exact Subtype.ext (ho _ _ (h i hi) (h j hj))

theorem reverse_mates (B : ∀ R, (L.localPlan R).BlockTrees) :
    ∃ C : ChildTrees D, ReverseCover L C ∧
      (∀ R, (L.localPlan R).liftEdges (B R).all ⊆ C.tree R) ∧
      (∀ k, P.onlyOne k → ∃ e ∈ C.tree (L.site k),
        Sym2.map (L.site k).childAt e = s((L.step k).U,(L.step k).V)) ∧
      Nonempty (P.Placed C) := by
  choose E hE using fun R => P.regional_mates R (B R)
  choose f hf he using fun R => (hE R).2.2
  let C : ChildTrees D := ⟨fun R => (E R).edges,fun R => (E R).full⟩
  refine ⟨C,fun R => (hE R).1,fun R => (E R).keeps,
    fun k => (hE (L.site k)).2.1 k rfl,⟨⟨fun i => f _ ⟨i,rfl⟩,?_,?_⟩⟩⟩
  · have inj (R S : D.Region) (i : P.regional R) (j : P.regional S)
        (h : (⟨R,f R i⟩ : C.Edge) = ⟨S,f S j⟩) : i.val = j.val := by
      obtain ⟨rfl,h'⟩ := Sigma.mk.inj h
      exact congrArg Subtype.val (hf R (eq_of_heq h'))
    exact fun i j h => inj _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ h
  · intro i
    let R := L.site (P.owner i)
    let e : ↥(C.tree R) := f R ⟨i,rfl⟩
    exact (congrArg (Sym2.map R.childAt) (C.ends_mk R e)).trans (he R ⟨i,rfl⟩)

end Reservations.Assembly.ContactPlan
