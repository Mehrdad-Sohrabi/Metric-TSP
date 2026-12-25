import Reservations.SiteChronologyTree

/-! # Simultaneous physical links for a family of attachment requests (§12)

For each step a source may request one regular link, and there may be
additional links into distinct components disjoint from the regular requests.
The chosen links are indexed injectively by edges of one covering tree.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule Bands.Residual
set_option maxHeartbeats 2100000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  (L : D.Schedules hx) (I : Type)

structure ContactPlan where
  owner : I → Fin L.m
  source : I → Piece n
  target : I → Piece n
  extra : I → Prop
  removed : ∀ i, source i ∈ (L.step (owner i)).ends
  remaining : ∀ i, target i ∈ (L.step (owner i)).rest
  adj : ∀ i, (L.site (owner i)).graph.Adj (source i) (target i)
  regular : ∀ i j, ¬ extra i → ¬ extra j → owner i = owner j → source i = source j → i = j
  separate : ∀ i j, extra i → owner i = owner j →
    target j ∈ cluster (L.site (owner i)).graph (L.step (owner i)).rest (target i) → i = j

namespace ContactPlan
variable {I L} (P : ContactPlan L I)

abbrev regional (R : D.Region) := {i : I // L.site (P.owner i) = R}

theorem regional_contacts (R : D.Region) :
    ∃ cts : (L.localPlan R).TimedContacts (P.regional R),
      ∀ i, Sym2.map R.childAt (cts.link i) = s(P.source i.val,P.target i.val) := by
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
    change Sym2.map R.childAt s(u i,v i) = _
    rw [Sym2.map_mk,hu,hv]

theorem regional_completion [Fintype I] (R : D.Region) (B : (L.localPlan R).BlockTrees) :
    ∃ E : Completion B, ∃ f : P.regional R → ↥E.edges, Function.Injective f ∧ ∀ i,
      Sym2.map R.childAt (f i).val = s(P.source i.val,P.target i.val) := by
  obtain ⟨cts,he⟩ := P.regional_contacts R
  obtain ⟨E,hE⟩ := cts.complete B
  exact ⟨E,fun i => ⟨cts.link i,(mem_sdiff.mp (hE i)).1⟩,
    fun _ _ hf => cts.link_injective (congrArg Subtype.val hf),he⟩

structure Placed (C : ChildTrees D) where
  pick : ∀ i, ↥(C.tree (L.site (P.owner i)))
  injective : Function.Injective (fun i => (⟨L.site (P.owner i),pick i⟩ : C.Edge))
  realized : ∀ i, let A := C.adj (L.site (P.owner i)) (pick i)
                  s(A.U,A.V) = s(P.source i,P.target i)

private theorem fiber_inj {A B : Type} {Q : B → Type} (f : A → B)
    (g : ∀ b, {a // f a = b} → Q b) (hg : ∀ b, Function.Injective (g b)) :
    Function.Injective (fun a => (⟨f a,g (f a) ⟨a,rfl⟩⟩ : Sigma Q)) := by
  have h (b c : B) (i : {a // f a = b}) (j : {a // f a = c})
      (he : (⟨b,g b i⟩ : Sigma Q) = ⟨c,g c j⟩) : i.val = j.val := by
    obtain ⟨rfl,h'⟩ := Sigma.mk.inj he
    exact congrArg Subtype.val (hg b (eq_of_heq h'))
  exact fun a b he => h _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ he

theorem covering [Fintype I] (B : ∀ R, (L.localPlan R).BlockTrees) :
    ∃ C : ChildTrees D, (∀ R, (L.localPlan R).liftEdges (B R).all ⊆ C.tree R) ∧
      Nonempty (P.Placed C) := by
  choose E f hf he using fun R => P.regional_completion R (B R)
  let C : ChildTrees D := ⟨fun R => (E R).edges,fun R => (E R).full⟩
  refine ⟨C,fun R => (E R).keeps,⟨⟨fun i => f _ ⟨i,rfl⟩,?_,?_⟩⟩⟩
  · exact fiber_inj (Q := fun R => ↥(C.tree R)) (fun i => L.site (P.owner i)) f hf
  · intro i
    let R := L.site (P.owner i)
    let e : ↥(C.tree R) := f R ⟨i,rfl⟩
    exact (congrArg (Sym2.map R.childAt) (C.ends_mk R e)).trans (he R ⟨i,rfl⟩)

end ContactPlan
end Reservations.Assembly
