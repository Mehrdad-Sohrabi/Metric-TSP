import Reservations.MultiLevel

/-!
# Geometric lifting for the directed covering LP

A hierarchy consists of nested city sets and their immediate children.
A primary has its head in the designated child and its tail elsewhere
in the same parent. Extra arcs are unrestricted. Auxiliary arcs can count
only at their specified node.

All lifted tests, including the dummy tests for primary endpoints, are
indexed by the actual pair of city sets. Thus equal pairs are identified
automatically. No path representation or lifted order is required as input.
-/
noncomputable section
namespace Reservations.Hierarchy
open Finset Cover Multi Wall
open scoped Classical
set_option maxHeartbeats 1800000
variable {U P C D : Type} [PartialOrder P] [DecidableEq U] {V : P → Type}

/-- The child types may be empty at leaves. A nonleaf has at least two
children. The locator records the child containing a point if one exists. -/
structure Cells (U : Type) [DecidableEq U] {P : Type} [PartialOrder P] (V : P → Type) where
  node : P → Finset U
  child : ∀ p, V p → P
  near : ∀ p d, child p d < p
  maximal : ∀ p d r, child p d ≤ r → r < p → child p d = r
  branch : ∀ p (d : V p), ∃ e, e ≠ d
  point : ∀ p, (node p).Nonempty
  order : ∀ p q, node p ⊆ node q ↔ p ≤ q
  chain : ∀ p q, (node p ∩ node q).Nonempty → p ≤ q ∨ q ≤ p
  locate : ∀ p, U → Option (V p)
  found : ∀ p x d, locate p x = some d ↔ x ∈ node (child p d)

namespace Cells
variable (H : Cells U V)
abbrev Pair (U : Type) := Finset U × Finset U
structure Shape (p : P) (t : Pair U) : Prop where
  ne : t.1.Nonempty
  sub : t.1 ⊆ t.2
  within : t.2 ⊆ H.node p
  minimal : ∀ r, t.2 ⊆ H.node r → p ≤ r
  stable : ∀ r, r < p → (H.node r ∩ t.1).Nonempty → H.node r ⊆ t.1

abbrev Index (H : Cells U V) := {t : Pair U // ∃ p, H.Shape p t}
def owner (i : H.Index) : P := i.property.choose
def asTest (i : H.Index) : Test U := ⟨i.val.1,i.val.2⟩
theorem shape (i : H.Index) : H.Shape (H.owner i) i.val := i.property.choose_spec

theorem owner_eq {p : P} {i : H.Index} (s : H.Shape p i.val) : H.owner i = p :=
  le_antisymm ((H.shape i).minimal _ s.within) (s.minimal _ (H.shape i).within)

theorem monotone : Monotone H.owner := by
  intro i j h
  have ho : i.val.2 ⊆ j.val.2 := (show i.val ≤ j.val from h).2
  exact (H.shape i).minimal _ (ho.trans (H.shape j).within)

theorem nested {i j : H.Index} (lt : H.owner i < H.owner j)
    (meet : (i.val.1 ∩ j.val.1).Nonempty) : i ≤ j := by
  obtain ⟨u,hu⟩ := meet
  obtain ⟨hi,hj⟩ := mem_inter.mp hu
  have s := H.shape i
  have sub := (H.shape j).stable _ lt ⟨u,mem_inter.mpr ⟨s.within (s.sub hi),hj⟩⟩
  exact show i.val ≤ j.val from ⟨s.sub.trans (s.within.trans sub),
    s.within.trans (sub.trans (H.shape j).sub)⟩

theorem meet_chain {i j : H.Index} (meet : (i.val.1 ∩ j.val.1).Nonempty) :
    H.owner i ≤ H.owner j ∨ H.owner j ≤ H.owner i := by
  obtain ⟨u,h⟩ := meet
  obtain ⟨hi,hj⟩ := mem_inter.mp h
  exact H.chain _ _ ⟨u,mem_inter.mpr ⟨(H.shape i).within ((H.shape i).sub hi),
    (H.shape j).within ((H.shape j).sub hj)⟩⟩

def dummy (p : P) : H.Index := by
  refine ⟨(H.node p,H.node p),p,H.point p,Subset.rfl,Subset.rfl,?_,?_⟩
  · exact fun r s => (H.order p r).mp s
  · exact fun r h _ => (H.order r p).mpr h.le

theorem dummy_val (p : P) : (H.dummy p).val = (H.node p,H.node p) := rfl

theorem dummy_owner (p : P) : H.owner (H.dummy p) = p := by
  apply H.owner_eq
  exact ⟨H.point p,Subset.rfl,Subset.rfl,fun r => (H.order p r).mp,
    fun r h _ => (H.order r p).mpr h.le⟩

theorem dummy_le {p : P} {j : H.Index}
    (meet : ((H.dummy p).val.1 ∩ j.val.1).Nonempty) : H.dummy p ≤ j ∨ j ≤ H.dummy p := by
  have hc := H.meet_chain meet
  rw [H.dummy_owner] at hc
  rcases hc with hp|hp
  · rcases hp.eq_or_lt with hp|hp
    · right
      have sub := (H.shape j).within.trans ((H.order _ _).mpr hp.ge)
      exact show j.val ≤ (H.dummy p).val from ⟨(H.shape j).sub.trans sub,sub⟩
    · exact .inl (H.nested (by rw [H.dummy_owner]; exact hp) meet)
  · right
    have sub := (H.shape j).within.trans ((H.order _ _).mpr hp)
    exact show j.val ≤ (H.dummy p).val from ⟨(H.shape j).sub.trans sub,sub⟩

variable {p : P}
def expand (Z : Finset (V p)) : Finset U := Z.biUnion fun d => H.node (H.child p d)

theorem expand_iff {u : U} {Z : Finset (V p)} :
    u ∈ H.expand Z ↔ ∃ d ∈ Z, H.locate p u = some d := by
  rw [expand,mem_biUnion]
  simp only [H.found]

theorem expands {Z Y : Finset (V p)} (h : Z ⊆ Y) : H.expand Z ⊆ H.expand Y := by
  intro u hu
  obtain ⟨d,hd,hu⟩ := H.expand_iff.mp hu
  exact H.expand_iff.mpr ⟨d,h hd,hu⟩

theorem expand_sub {Z : Finset (V p)} : H.expand Z ⊆ H.node p := by
  intro u hu
  obtain ⟨d,_,hu⟩ := mem_biUnion.mp hu
  exact (H.order _ _).mpr (H.near p d).le hu

theorem expand_stable {Z : Finset (V p)} (r : P) (hr : r < p)
    (meet : (H.node r ∩ H.expand Z).Nonempty) : H.node r ⊆ H.expand Z := by
  obtain ⟨u,h⟩ := meet
  obtain ⟨h₁,h₂⟩ := mem_inter.mp h
  obtain ⟨d,hd,h₂⟩ := mem_biUnion.mp h₂
  have sub : r ≤ H.child p d := by
    rcases H.chain r (H.child p d) ⟨u,mem_inter.mpr ⟨h₁,h₂⟩⟩ with h|h
    · exact h
    · exact (H.maximal p d r h hr).ge
  exact fun _ h => mem_biUnion.mpr ⟨d,hd,(H.order _ _).mpr sub h⟩

variable {adj : V p → V p → Prop}
theorem lift_shape (conn : ∀ d e, Relation.ReflTransGen adj d e)
    {X : Test (V p)} (h : X.Closed adj) :
    H.Shape p (H.expand X.inside,H.expand X.outside) := by
  obtain ⟨d,hd⟩ := h.nonempty
  obtain ⟨u,hu⟩ := H.point (H.child p d)
  refine ⟨⟨u,mem_biUnion.mpr ⟨d,hd,hu⟩⟩, H.expands h.sub,H.expand_sub,?_,H.expand_stable⟩
  intro r hr
  have hc := H.chain p r ⟨u,mem_inter.mpr ⟨(H.order _ _).mpr (H.near p d).le hu,
    hr (mem_biUnion.mpr ⟨d,h.sub hd,hu⟩)⟩⟩
  rcases hc with hc|hc
  · exact hc
  rcases hc.eq_or_lt with e|lt
  · exact e.ge
  have same (i) (hi : i ∈ X.outside) : H.child p i = r :=
    H.maximal p i r ((H.order _ _).mp fun _ h => hr (mem_biUnion.mpr ⟨i,hi,h⟩)) lt
  have only (i) (hi : i ∈ X.outside) : i = d := by
    have he : H.child p i = H.child p d := (same i hi).trans (same d (h.sub hd)).symm
    have hi' : u ∈ H.node (H.child p i) := he.symm ▸ hu
    exact Option.some.inj (((H.found _ _ _).mpr hi').symm.trans ((H.found _ _ _).mpr hu))
  obtain ⟨e,he⟩ := H.branch p d
  exfalso
  apply he
  clear he
  induction conn d e with
  | refl => rfl
  | @tail v w _ step ih =>
    exact only w (h.near v (by rw [ih]; exact hd) w step)

theorem strict_above (d : V p) {i : H.Index} (h : H.dummy (H.child p d) < i)
    (hne : H.owner i ≠ p) : H.node p ⊆ i.val.1 := by
  have inn : H.node (H.child p d) ⊆ i.val.1 :=
    (show (H.dummy (H.child p d)).val ≤ i.val from h.le).1
  have sub : H.child p d ≤ H.owner i := (H.order _ _).mp
    (inn.trans ((H.shape i).sub.trans (H.shape i).within))
  have proper : H.child p d < H.owner i := by
    refine sub.lt_of_ne fun e => h.not_ge ?_
    have hs := (H.shape i).within.trans ((H.order _ _).mpr e.ge)
    exact show i.val ≤ (H.dummy _).val from ⟨(H.shape i).sub.trans hs,hs⟩
  obtain ⟨u,hu⟩ := H.point (H.child p d)
  have up := (H.order _ _).mpr (H.near p d).le hu
  have step := inn hu
  have comp := H.chain p (H.owner i)
    ⟨u,mem_inter.mpr ⟨up,(H.shape i).within ((H.shape i).sub step)⟩⟩
  refine (H.shape i).stable p ?_ ⟨u,mem_inter.mpr ⟨up,step⟩⟩
  rcases comp with le|le
  · exact le.lt_of_ne (Ne.symm hne)
  · exact (proper.ne (H.maximal p d _ sub (le.lt_of_ne hne))).elim

variable [∀ p, DecidableEq (V p)]
def project (p : P) (a : U × U) : Option (V p × Option (V p)) :=
  (H.locate p a.1).map fun d => (d,H.locate p a.2)

theorem local_coeff (a : U × U) (X : Test (V p)) :
    Test.coeff (H.project p a) X =
    Test.coeff (some (a.1,some a.2)) ⟨H.expand X.inside,H.expand X.outside⟩ := by
  cases h₁ : H.locate p a.1 <;> cases h₂ : H.locate p a.2 <;>
    simp [project,Test.coeff,H.expand_iff,h₁,h₂]

variable {S : ∀ p, Finset (Test (V p))} {graph : ∀ p, V p → V p → Prop}

def loc (conn : ∀ p d e, Relation.ReflTransGen (graph p) d e)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (graph p)) (i : Rows S) : H.Index :=
  ⟨(H.expand i.snd.val.inside,H.expand i.snd.val.outside),i.fst,
    H.lift_shape (conn i.fst) ((allTests _ _).mp i.snd.property).1⟩

omit [∀ p, DecidableEq (V p)] in
theorem loc_owner (conn : ∀ p d e, Relation.ReflTransGen (graph p) d e)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (graph p)) (i : Rows S) :
    H.owner (H.loc conn allTests i) = i.fst :=
  H.owner_eq (H.lift_shape (conn i.fst) ((allTests _ _).mp i.snd.property).1)

variable [DecidableEq P]

def arcs (sc : C → Scope D P) (parent : D → P) (edge : C → U × U) : LocalArcs V C :=
  fun p j => if (sc j).counts parent p then H.project p (edge j) else none

/-- Parent, designated child and ordered endpoints are the only geometric
data required of primary copies. The first endpoint is the head. -/
def Primaries (sc : C → Scope D P) (parent : D → P)
    (design : ∀ d, V (parent d)) (edge : C → U × U) : Prop :=
  ∀ j d, sc j = .primary d →
    (edge j).1 ∈ H.node (H.child (parent d) (design d)) ∧
    (edge j).2 ∉ H.node (H.child (parent d) (design d)) ∧
    (edge j).2 ∈ H.node (parent d)

def lift (conn : ∀ p d e, Relation.ReflTransGen (graph p) d e)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (graph p))
    (sc : C → Scope D P) (parent : D → P) (design : ∀ d, V (parent d))
    (edge : C → U × U) (ok : H.Primaries sc parent design edge) :
    Lift S (H.arcs sc parent edge) (fun j => (sc j).direction) U H.Index where
  test := H.asTest
  loc := H.loc conn allTests
  attach d := H.dummy (H.child _ (design d))
  owner := H.owner
  parent := parent
  globalArc j := some ((edge j).1,some (edge j).2)
  scope := sc
  order _ _ := Iff.rfl
  nonempty i := (H.shape i).ne
  mono := H.monotone
  lower d := by rw [H.dummy_owner]; exact H.near _ _
  directions _ := rfl
  entry p i j := by
    rw [H.loc_owner]
    change Test.coeff (H.arcs sc parent edge p j) i.val =
      if (sc j).counts parent p then _ else _
    unfold arcs
    split
    · exact H.local_coeff _ _
    · rfl
  primary j d hj := by
    obtain ⟨ih,ot,_⟩ := ok j d hj
    simp [asTest,dummy_val,Test.coeff,ih,ot]
  ancestor j d hj i lt hn := by
    have tail := (ok j d hj).2.2
    have ho := (H.shape i).sub (H.strict_above (design d) lt hn tail)
    simp [asTest,Test.coeff,ho]
  dummy d i meet := H.dummy_le meet
  different i j h meet := by
    let a := H.loc conn allTests i
    let b := H.loc conn allTests j
    change (a.val.1 ∩ b.val.1).Nonempty at meet
    have ne : H.owner a ≠ H.owner b := by
      unfold a b
      rw [H.loc_owner,H.loc_owner]
      exact h
    rcases H.meet_chain meet with e|e
    · exact .inl (H.nested (e.lt_of_ne ne) meet)
    · exact .inr (H.nested (e.lt_of_ne ne.symm) (by rw [inter_comm]; exact meet))
  same p i j meet := by
    obtain ⟨u,hu⟩ := meet
    obtain ⟨hi,hj⟩ := mem_inter.mp hu
    obtain ⟨d,hd,he⟩ := (H.expand_iff (Z := i.val.inside)).mp hi
    obtain ⟨e,hw,ht⟩ := (H.expand_iff (Z := j.val.inside)).mp hj
    have eq := Option.some.inj (he.symm.trans ht)
    exact ⟨d,mem_inter.mpr ⟨hd,eq.symm ▸ hw⟩⟩
  preserve p i j below := by
    exact show (H.loc conn allTests ⟨p,i⟩).val ≤ (H.loc conn allTests ⟨p,j⟩).val from
      ⟨H.expands below.1,H.expands below.2⟩

variable [DecidableEq D]

/- The root twin is outside every retained node. One extra from it to
each city suffices for availability on every nonprimary row. -/
omit [DecidableEq P] in
theorem available (allTests : ∀ p X, X ∈ S p ↔ X.Valid (graph p))
    {sc : C → Scope D P} {edge : C → U × U} (parent : D → P)
    (primary : ∀ d, ∃ j, sc j = .primary d)
    (r : U) (outside : ∀ p, r ∉ H.node p)
    (extras : ∀ u, u ≠ r → ∃ j, sc j = .extra ∧ edge j = (u,r))
    (i : Rows S ⊕ D) :
    ∃ j, incidence S (H.arcs sc parent edge) (fun j => (sc j).direction) i j = 1 := by
  rcases i with ⟨p,t⟩ | d
  · obtain ⟨d,hd⟩ := ((allTests _ _).mp t.property).1.nonempty
    obtain ⟨u,hu⟩ := H.point (H.child p d)
    have ine : u ≠ r := by
      rintro rfl
      exact outside _ hu
    obtain ⟨j,hj,he⟩ := extras u ine
    have h₁ := (H.found p u d).mpr hu
    have h₂ : H.locate p r = none := by
      cases h : H.locate p r with
      | none => rfl
      | some e => exact (outside _ ((H.found _ _ _).mp h)).elim
    refine ⟨j,?_⟩
    change Test.coeff (H.arcs sc parent edge p j) t.val = 1
    simp [arcs,hj,he,Scope.counts,project,h₁,h₂,Test.coeff,hd]
  · obtain ⟨j,hj⟩ := primary d
    exact ⟨j, by simp [incidence,hj,Scope.direction]⟩

variable [Fintype U] [Fintype P] [∀ p, Fintype (V p)] [Fintype D] [Fintype C]

/-- Existence, integrality, the coordinate bound and a laminar optimal dual
for the actual city-pair columns and locally connected child graphs. -/
theorem geometric_cover (conn : ∀ p d e, Relation.ReflTransGen (graph p) d e)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (graph p))
    (sc : C → Scope D P) (parent : D → P) (design : ∀ d, V (parent d))
    (edge : C → U × U) (ok : H.Primaries sc parent design edge)
    (primary : ∀ d, ∃ j, sc j = .primary d)
    (r : U) (outside : ∀ p, r ∉ H.node p)
    (extras : ∀ u, u ≠ r → ∃ j, sc j = .extra ∧ edge j = (u,r))
    {cost : C → ℝ} (hc : 0 ≤ cost) :
    let A := incidence S (H.arcs sc parent edge) (fun j => (sc j).direction)
    let b : Rows S ⊕ D → ℝ := demand S
    ∃ x ∈ (TDI.cover A b).extremePoints ℝ, TDI.minimizes (TDI.cover A b) cost x ∧
      TDI.integral x ∧ (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) ∧
      ∃ z ∈ TDI.packing A cost, Laminar z ∧ z ⬝ᵥ b = cost ⬝ᵥ x := by
  obtain ⟨x,hx,hm,hi,ht,z,hz,hval⟩ := Multi.optimal_cover
    (H.lift conn allTests sc parent design edge ok) conn allTests hc
    (H.available allTests parent primary r outside extras)
  obtain ⟨y,hn,hl,loads,price⟩ := simultaneous conn allTests (H.arcs sc parent edge)
    (fun j => (sc j).direction) z hz.1
  exact ⟨x,hx,hm,hi,ht,y,⟨hn,fun j => (loads j).trans (hz.2 j)⟩,hl,price.trans hval⟩

end Cells
end Reservations.Hierarchy
