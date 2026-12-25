import CloudFlexWiringPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# One common child tree for all physical requests

The witnessed forest in each region is exactly the output of its scan.
The construction injects the original demands into actual paid links.
No consistency of the regional indexings is necessary.
-/
noncomputable section
namespace Reservations.Paper.Attach
open Flex Cable Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic Assembly
open Bands Bands.Region Grid Laminar SmallCut
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {I : Type} [Fintype I] {P : ContactPlan L I}
  {B : ∀ R, (L.localPlan R).BlockTrees}

def Matches (P : ContactPlan L I) (B : ∀ R, (L.localPlan R).BlockTrees)
    (R : d.Region) (p : Input) : Prop :=
  ∃ (σ : Equiv.Perm (Fin R.children.card))
      (Q : (L.localPlan R).TimedContacts (P.regional R)),
    Valid σ Q (B R) p ∧
    (∀ u : Fin R.children.card, members n (p.1.1.getD u.val []) = R.childAt (σ u)) ∧
    (∀ i, Q.whenAt i = L.step (P.owner i.val) ∧
      Sym2.map R.childAt (Q.link i) = s(P.source i.val,P.target i.val))

def Result (R : d.Region) (p : Input) (T : Labels R.children.card) : Prop :=
  ∃ σ : Equiv.Perm (Fin R.children.card),
    p.1.1.length = R.children.card ∧
    (∀ u : Fin R.children.card, members n (p.1.1.getD u.val []) = R.childAt (σ u)) ∧
    connect p = writeRows (encoded σ T)

theorem Matches.cover {R : d.Region} {p : Input} (h : Matches P B R p) :
    ∃ T : Labels R.children.card, Result R p T ∧ Forest T R.full ∧
      (L.localPlan R).respectsDeletion T ∧ (L.localPlan R).liftEdges (B R).all ⊆ T ∧
      (∀ k, L.site k = R → P.onlyOne k →
        ∃ e ∈ T, Sym2.map R.childAt e = s((L.step k).U,(L.step k).V)) ∧
      ∃ f : P.regional R → ↥T, Function.Injective f ∧ ∀ i,
        Sym2.map R.childAt (f i).val = s(P.source i.val,P.target i.val) := by
  obtain ⟨σ,Q,hv,hu,he⟩ := h
  obtain ⟨ht,hk,hr,hm,one⟩ := Q.wired_spec (B R) _ (ordinal_inj σ).injOn
  refine ⟨_,⟨σ,hv.size,hu,hv.instance_spec.output R.fullEdges_sub⟩,ht,hr,hk,?_,
    fun i => ⟨Q.link i,hm i⟩,
    fun _ _ hf => Q.link_injective (congrArg Subtype.val hf),fun i => (he i).2⟩
  intro k hk ho
  have hs := L.in_plan k
  rw [hk] at hs
  refine one _ hs (fun i j hi hj => ?_)
  have hi' (i : P.regional R) (hi : Q.whenAt i = L.step k) : P.owner i.val = k :=
    L.same_step (i.property.trans hk.symm) ((he i).1.symm.trans hi)
  exact Subtype.ext (ho _ _ (hi' i hi) (hi' j hj))

theorem common_cover (V : d.Region → Input) (h : ∀ R, Matches P B R (V R)) :
    ∃ C : ChildTrees d, (∀ R, Result R (V R) (C.tree R)) ∧ ReverseCover L C ∧
      (∀ R, (L.localPlan R).liftEdges (B R).all ⊆ C.tree R) ∧
      (∀ k, P.onlyOne k → ∃ e ∈ C.tree (L.site k),
        Sym2.map (L.site k).childAt e = s((L.step k).U,(L.step k).V)) ∧
      Nonempty (P.Placed C) := by
  choose T hres ht hr hb hm hf using fun R => (h R).cover
  choose f hinj he using hf
  let C : ChildTrees d := ⟨T,ht⟩
  refine ⟨C,hres,hr,hb,fun k => hm (L.site k) k rfl,
     ⟨⟨fun i => f _ ⟨i,rfl⟩,?_,?_⟩⟩⟩
  · have inj (R S : d.Region) (i : P.regional R) (j : P.regional S)
        (h : (⟨R,f R i⟩ : C.Edge) = ⟨S,f S j⟩) : i.val = j.val := by
      obtain ⟨rfl,h'⟩ := Sigma.mk.inj h
      exact congrArg Subtype.val (hinj R (eq_of_heq h'))
    exact fun i j hj => inj _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ hj
  · intro i
    let R := L.site (P.owner i)
    let e : ↥(C.tree R) := f R ⟨i,rfl⟩
    exact (congrArg (Sym2.map R.childAt) (C.ends_mk R e)).trans (he R ⟨i,rfl⟩)

end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.common_cover
