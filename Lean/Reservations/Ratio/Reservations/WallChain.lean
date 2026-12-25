import Reservations.LocalWalls
import Reservations.Hierarchy
import Reservations.Purchase

/-!
# Deletion along a retained hierarchy

We use the LP tests on the actual multiplicity units. At an ancestor of
the group both primary heads are in the wall. At the owner, both primaries
are excluded by the LP. A counted auxiliary reaches both sides of its split
at an ancestor, and reaches the intact wall at the owner.
-/
noncomputable section
namespace Reservations.Cover
open Finset Multi Purchase Hierarchy
open scoped Classical
set_option maxHeartbeats 1200000

variable {U P I J C : Type} [PartialOrder P] [DecidableEq U] {V : P → Type}

def level (H : Cells U V) (adj : ∀ p, V p → V p → Prop) (p : P) : Level U (V p) where
  part := H.locate p
  point d := (H.point (H.child p d)).choose
  located d := (H.found _ _ _).mpr (H.point (H.child p d)).choose_spec
  adj := adj p

/-- Usual properties of retained children and of the original joins.
All relations in this structure concern the graph before any deletion. -/
structure Layout (H : Cells U V) (adj : ∀ p, V p → V p → Prop) (B : Basis U I J)
    (owner : I → P) (top : P) (r : U) : Prop where
  exterior : ∀ x, x ∉ H.node top ↔ x = r
  above : ∀ p, p ≠ top → ∃ q d, H.child q d = p
  partition : ∀ p, Nonempty (V p) → ∀ x ∈ H.node p, ∃ d, H.locate p x = some d
  internal : ∀ p d, Subtree B.left {x | H.locate p x = some d}
  linked : ∀ p d e, adj p d e → ∃ i,
    Nonempty (B.Link (level H adj p) i d e) ∨ Nonempty (B.Link (level H adj p) i e d)
  assigned : ∀ i, ∃ d e, Nonempty (B.Link (level H adj (owner i)) i d e)
  connected : ∀ p d e, Relation.ReflTransGen (adj p) d e
  inj : Function.Injective B.partner

/-- The LP distinguishes three ways of producing a local directed arc. -/
inductive Origin (B : Basis U I J) (owner : I → P) (p : P) (L : Level U (V p))
    (d : V p) (t : Option (V p)) : Prop where
  | extra (e : U × U) (bought : B.Extra e)
      (head : L.part e.1 = some d) (tail : L.part e.2 = t)
  | primary (i : I) (b : Bool) (outside : owner i ≠ p)
      (head : L.part (B.primary i b).1 = some d) (tail : L.part (B.primary i b).2 = t)
  | auxiliary (e : V p) (ht : t = some e) (a : B.Auxiliary L d e)

variable {H : Cells U V} {adj : ∀ p, V p → V p → Prop}
    {B : Basis U I J} {owner : I → P} {top : P} {r : U}
    {p : P} {d e w : V p} {g : I} {t : Option (V p)}
    {arcs : LocalArcs V C} {x : C → ℝ}

def Origins (H : Cells U V) (adj : ∀ p, V p → V p → Prop) (B : Basis U I J)
    (owner : I → P) (arcs : LocalArcs V C) (x : C → ℝ) : Prop :=
  ∀ p (a : Units x) d t, arcs p a.1 = some (d,t) →
    Origin B owner p (level H adj p) d t

namespace Layout
variable (A : Layout H adj B owner top r)
include A

theorem outside (h : Nonempty (V p)) (u : U) : H.locate p u = none ↔ u ∉ H.node p := by
  constructor
  · intro hu hm
    obtain ⟨d,hd⟩ := A.partition p h u hm
    rw [hu] at hd
    contradiction
  · intro hu
    cases hl : H.locate p u with
    | none => rfl
    | some j => exact False.elim (hu ((H.order _ _).mpr (H.near p j).le
        ((H.found _ _ _).mp hl)))

theorem in_wall (h : owner g ≤ H.child p w) (b : Bool) :
    H.locate p (B.primary g b).1 = some w ∧ H.locate p (B.primary g b).2 = some w := by
  obtain ⟨a,c,⟨link⟩⟩ := A.assigned g
  have sub (u : U) (j : V (owner g)) (hu : H.locate (owner g) u = some j) :
      H.locate p u = some w :=
    (H.found _ _ _).mpr ((H.order _ _).mpr ((H.near _ _).le.trans h)
      ((H.found _ _ _).mp hu))
  cases b
  · obtain ⟨j,hj⟩ := link.forward.below _ link.forward.tail
    exact ⟨sub _ a link.forward.head,sub _ j hj⟩
  · obtain ⟨j,hj⟩ := link.backward.below _ link.backward.tail
    exact ⟨sub _ c link.backward.head,sub _ j hj⟩

theorem other {i : I} (h : owner g ≤ H.child p w) (a : B.Link (level H adj p) i d e) :
    i ≠ g := by
  rintro rfl
  obtain ⟨hh,ht⟩ := A.in_wall h false
  have hd : w = d := Option.some.inj (hh.symm.trans a.forward.head)
  exact a.forward.away _ a.forward.tail (ht.trans (congrArg some hd))

theorem off_wall (h : owner g ≤ H.child p w) :
    (level H adj p).Intact (B.reaches g) w := by
  have hh := (A.in_wall h false).1
  have clear : ∀ j, j ≠ w → B.Clear g {x | H.locate p x = some j} := by
    intro j hj hg
    exact hj (Option.some.inj ((show H.locate p (B.left g).1 = some j from hg.1).symm.trans hh))
  have live : ∀ j, j ≠ w → B.ChildLive (level H adj p) g j := by
    intro j hj
    exact B.intact (A.internal p j) (clear j hj) _ ((level H adj p).located j)
  refine ⟨live, ?_⟩
  intro d e hd he heq
  obtain ⟨i,l|l⟩ := A.linked p d e heq
  · exact l.some.connect A.inj (A.other h l.some) (live d hd) (live e he)
  · exact (B.equivalence g).symm (l.some.connect A.inj (A.other h l.some) (live e he) (live d hd))

theorem above_live (h : owner g ≤ H.child p w)
    {W : Set (V p)} (inner : (level H adj p).Inner w W) (hd : d ∈ W)
    (out : ∀ k, t = some k → k ≠ w ∧ k ∉ W)
    (o : Origin B owner p (level H adj p) d t) :
    ∃ u v, H.locate p u = some d ∧ B.reaches g u v ∧ H.locate p v = t := by
  cases o with
  | extra a hb ha ht => exact ⟨_,_,ha,B.extra_live g hb,ht⟩
  | primary i b _ ha ht =>
    have ne : i ≠ g := by
      rintro rfl
      have eq := Option.some.inj (ha.symm.trans (A.in_wall h b).1)
      exact inner.2.1 (eq ▸ hd)
    exact ⟨_,_,ha,B.primary_live A.inj b ne,ht⟩
  | auxiliary e ht a =>
    have hw := a.forces inner hd (out e ht)
    have no {j : V p} (s : B.Spoke (level H adj p) a.wall j a.side) : s.i ≠ g := by
      rcases s.arm with l|l <;> exact A.other h l
    have hh := (A.in_wall h false).1.trans (congrArg some hw.symm)
    exact ⟨_,_,(level H adj p).located d,a.above A.inj (no a.first) (no a.second) hh,
      ((level H adj p).located e).trans ht.symm⟩

theorem own_live (h : owner g = p) (link : B.Link (level H adj p) g d e)
    {k : V p} (o : Origin B owner p (level H adj p) k t) :
    ∃ u v, H.locate p u = some k ∧ B.reaches g u v ∧ H.locate p v = t := by
  cases o with
  | extra a hb ha ht => exact ⟨_,_,ha,B.extra_live g hb,ht⟩
  | primary i b hi ha ht =>
    exact ⟨_,_,ha,B.primary_live A.inj b (fun eq => hi (eq ▸ h)),ht⟩
  | auxiliary j ht a =>
    exact ⟨_,_,(level H adj p).located k,a.owner A.inj (link.children (A.internal p)),
      ((level H adj p).located j).trans ht.symm⟩

theorem survives (link : B.Link (level H adj p) g d e)
    (u v : V p) (adjacent : adj p u v)
    (ne : ¬ (u = d ∧ v = e ∨ u = e ∧ v = d)) :
    B.reaches g ((level H adj p).point u) ((level H adj p).point v) := by
  have live := link.children (A.internal p)
  have eq {j k} (a : B.Link (level H adj p) g j k) : j = d ∧ k = e :=
    ⟨Option.some.inj (a.forward.head.symm.trans link.forward.head),
      Option.some.inj (a.backward.head.symm.trans link.backward.head)⟩
  obtain ⟨i,l|l⟩ := A.linked p u v adjacent
  · exact l.some.connect A.inj (by rintro rfl; exact ne (.inl (eq l.some))) (live u) (live v)
  · apply (B.equivalence g).symm
    apply l.some.connect A.inj _ (live v) (live u)
    rintro rfl
    exact ne (.inr ⟨(eq l.some).2,(eq l.some).1⟩)

variable [Fintype C] [DecidableEq I] [∀ p, DecidableEq (V p)] [∀ p, Fintype (V p)]
    {S : ∀ p, Finset (Test (V p))} {target : C → Option (Dir I)}
    (all : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    (hx : x ∈ TDI.cover (incidence S arcs target) (demand S))
    (hb : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2)
    (orig : Origins H adj B owner arcs x)
include all hx hb orig

theorem above_test (h : owner g ≤ H.child p w) :
    (level H adj p).WallTest (B.reaches g) w := by
  apply Purchase.wall hx hb _ _ (all p)
  intro W inner a d t ha hd out
  exact A.above_live h inner hd out (orig p a d t ha)

theorem owner_test (h : owner g = p) (link : B.Link (level H adj p) g d e) :
    (level H adj p).Owner (B.reaches g) d e := by
  have live := fun a k t ha => A.own_live h link (orig p a k t ha)
  have test : ∀ w, (level H adj p).WallTest (B.reaches g) w :=
    fun w => Purchase.wall hx hb _ _ (all p) w
      (fun _ _ a k t ha _ _ => live a k t ha)
  refine ⟨A.connected p,link.children (A.internal p),A.survives link,?_,test d,test e⟩
  have full : (⟨univ,univ⟩ : Test (V p)) ∈ S p := (all p _).mpr
    ⟨⟨⟨d,mem_univ _⟩,Subset.rfl,fun _ _ _ _ => mem_univ _⟩,by simp [Test.wallSize]⟩
  exact Purchase.full hx hb _ _ full ∅ (by simp) (fun a _ k ha => live a k none ha)

variable [Fintype P]

-- Finiteness is used by the termination measure.
set_option linter.unusedSectionVars false in
theorem descent (g : I) (p : P) (hp : owner g ≤ p) (np : Nonempty (V p)) :
    Descent (B.reaches g) r (level H adj p).exterior := by
  by_cases ht : p = top
  · subst p
    have eq : (level H adj top).exterior = {r} := by
      ext x
      exact (A.outside np x).trans (A.exterior x)
    rw [eq]
    exact .root
  obtain ⟨q,w,hw⟩ := A.above p ht
  have hq : p < q := hw ▸ H.near q w
  have h : owner g ≤ H.child q w := by rw [hw]; exact hp
  have ih := descent g q (hp.trans hq.le) ⟨w⟩
  have eq : (level H adj p).exterior = (level H adj q).beyond w := by
    ext x
    change H.locate p x = none ↔ H.locate q x ≠ some w
    rw [A.outside np, ne_eq, H.found, hw]
  rw [eq]
  exact .step _ w ih (A.off_wall h) (A.above_test all hx hb orig h)
termination_by (Finset.univ.filter fun j : P => p < j).card
decreasing_by
  apply Finset.card_lt_card
  constructor
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,lt_trans hq (mem_filter.mp ha).2⟩
  · intro sub
    exact lt_irrefl q (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ q,hq⟩))).2

theorem certificate : B.WallCertificate r := by
  intro g
  obtain ⟨d,e,⟨link⟩⟩ := A.assigned g
  exact ⟨_,level H adj (owner g),d,e,A.descent all hx hb orig g _ le_rfl ⟨d⟩,
    A.owner_test all hx hb orig rfl link⟩

end Layout
end Reservations.Cover
#print axioms Reservations.Cover.Layout.certificate
