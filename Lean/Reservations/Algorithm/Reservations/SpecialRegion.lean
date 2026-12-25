import Reservations.PaperHeads
import Reservations.SpecialSplit

/-!
# Concrete special walls on the threshold diagram

The draft's auxiliary arc at a special wall `D` uses a split of `D` obtained by
deleting one edge of its original child tree. Here `D` is the vertex set `R.P` of a
region `R`, and the split deletes an edge `s(a,b)` of the prescribed child tree
`C.tree R`:

* `splitSide`, `splitSide_cover`, `splitSide_disjoint`: in a graph, the vertices
  reachable from `a` without the edge `s(a,b)`; without that edge every vertex of a
  connected graph is reachable from `a` or from `b`, and in an acyclic graph not
  from both.
* `regionSide`: the cities of the children of `R` on the side of `a`;
  `regionSide_sub`, `regionSide_cover`, `regionSide_disjoint`, and
  `regionSide_joined`: each side is joined by the primaries of the threshold offer,
  for any heads with `HeadSpec` (the children are joined, and the child-tree
  edges inside the side link them).
* `regionSpecial`: a `Special` structure (`SpecialSplit`) for the threshold diagram
  `diagramWith`, from a wall child `w = R.P` of a node `q`, a child-tree edge of
  `R`, two directions owned by `q` whose designated head is `w`, and an arm label
  from each side of the split into the opposite side of each direction's link.
* `Special.enters_family`: the auxiliary column of a special wall enters a test at
  its node whose inner set contains the first direction's opposite cell and whose
  outer set misses the second one's.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins SimpleGraph
open scoped Classical
set_option maxHeartbeats 4000000

section Split
variable {m : ℕ} (T : Finset (Sym2 (Fin m)))

/-- The vertices reachable from `a` in the graph of `T` without the edge `s(a,b)`. -/
def splitSide (a b : Fin m) : Finset (Fin m) :=
  univ.filter fun v => ((edgeGraph T).deleteEdges {s(a,b)}).Reachable a v

theorem mem_splitSide {a b v : Fin m} :
    v ∈ splitSide T a b ↔ ((edgeGraph T).deleteEdges {s(a,b)}).Reachable a v := by
  simp [splitSide]

theorem self_mem_splitSide (a b : Fin m) : a ∈ splitSide T a b :=
  (mem_splitSide T).mpr (Reachable.refl a)

theorem deleteEdges_swap (a b : Fin m) :
    (edgeGraph T).deleteEdges {s(b,a)} = (edgeGraph T).deleteEdges {s(a,b)} := by
  rw [Sym2.eq_swap]

/-- Without one edge, every vertex reachable from its first end is reachable from one of its
two ends. -/
theorem splitSide_cover {a b v : Fin m} (hv : (edgeGraph T).Reachable a v) :
    v ∈ splitSide T a b ∨ v ∈ splitSide T b a := by
  rw [mem_splitSide,mem_splitSide,deleteEdges_swap T a b]
  have h := (reachable_iff_reflTransGen a v).mp hv
  clear hv
  induction h with
  | refl => exact .inl (Reachable.refl a)
  | @tail u w _ hadj ih =>
    by_cases he : s(u,w) = s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact .inr (Reachable.refl _)
      · exact .inl (Reachable.refl _)
    · have h' : ((edgeGraph T).deleteEdges {s(a,b)}).Adj u w :=
        deleteEdges_adj.mpr ⟨hadj,fun h => he (Set.mem_singleton_iff.mp h)⟩
      rcases ih with h|h
      · exact .inl (h.trans h'.reachable)
      · exact .inr (h.trans h'.reachable)

/-- In an acyclic graph the two sides of an edge are disjoint. -/
theorem splitSide_disjoint (hac : (edgeGraph T).IsAcyclic) {a b : Fin m} (hab : s(a,b) ∈ T)
    (hne : a ≠ b) : Disjoint (splitSide T a b) (splitSide T b a) := by
  rw [Finset.disjoint_left]
  intro v hva hvb
  rw [mem_splitSide] at hva
  rw [mem_splitSide,deleteEdges_swap T a b] at hvb
  have hadj : (edgeGraph T).Adj a b := edgeGraph_adj.mpr ⟨hab,hne⟩
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hac hadj
  exact (isBridge_iff.mp hbr) (hva.trans hvb.symm)

end Split

variable {n : ℕ} {c x : Vec n} {d : Bands c x}

/-- The cities of the children of `R` on the side of `a` of its child-tree edge `s(a,b)`. -/
def regionSide (C : ChildTrees d) (R : d.Region) (a b : Fin R.children.card) : Finset (Fin n) :=
  (splitSide (C.tree R) a b).biUnion R.kid

theorem regionSide_sub (C : ChildTrees d) (R : d.Region) (a b : Fin R.children.card) :
    regionSide C R a b ⊆ R.P := by
  intro v hv
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  exact (R.mem_children.mp (R.kid_mem i)).2 hi

theorem regionSide_cover (C : ChildTrees d) (R : d.Region) (a b : Fin R.children.card) :
    R.P ⊆ regionSide C R a b ∪ regionSide C R b a := by
  intro v hv
  rw [← R.child_vertices] at hv
  obtain ⟨K,hK,hvK⟩ := mem_biUnion.mp hv
  obtain ⟨i,rfl⟩ := R.kid_onto hK
  have r : (edgeGraph (C.tree R)).Reachable a i := by
    rw [(C.forest R).reach]
    exact R.full_reach a i
  rcases splitSide_cover (C.tree R) (b := b) r with h|h
  · exact mem_union_left _ (mem_biUnion.mpr ⟨i,h,hvK⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,h,hvK⟩)

theorem regionSide_disjoint (C : ChildTrees d) (R : d.Region) {a b : Fin R.children.card}
    (hab : s(a,b) ∈ C.tree R) (hne : a ≠ b) :
    Disjoint (regionSide C R a b) (regionSide C R b a) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp hv
  obtain ⟨j,hj,hvj⟩ := mem_biUnion.mp hv'
  by_cases e : i = j
  · subst e
    exact Finset.disjoint_left.mp (splitSide_disjoint (C.tree R) (C.forest R).acyclic hab hne) hi hj
  · exact Finset.disjoint_left.mp (R.children_disjoint (R.kid_mem i) (R.kid_mem j)
      (fun h => e (R.kid_inj h))) hvi hvj

variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable {C : ChildTrees d} {T : Finset (Label n)}
  {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}
  (root : Fin n) (labels : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Finset (Label n))

/-- Each side of a child-tree edge of a region is joined by the primaries of the threshold
offer. -/
theorem regionSide_joined (hs : HeadSpec hn C heads) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (R : d.Region) (a b : Fin R.children.card) :
    (offer root heads labels).Joined ↑(Family.lift (regionSide C R a b)) := by
  let κ := ↥(splitSide (C.tree R) a b)
  let A : κ → Set (Cities n) := fun k => ↑(Family.lift (R.kid k.val))
  have hA : ∀ k, (offer root heads labels).Joined (A k) := fun k =>
    joined_cell _ C hT hc (paid_links_gen hn root labels hs) (free_links_gen hn root labels hs)
      (R.mem_children.mp (R.kid_mem k.val)).1
  let E : κ → κ → Prop := fun k l => s(k.val,l.val) ∈ C.tree R
  have hE : ∀ k l, E k l → ∃ i, (offer root heads labels).Links i (A k) (A l) := by
    intro k l hkl
    obtain ⟨i,hi⟩ := paid_links_gen hn root labels hs R ⟨_,hkl⟩
    have ends := C.ends_mk R ⟨_,hkl⟩
    change s((C.ends R ⟨_,hkl⟩).1,(C.ends R ⟨_,hkl⟩).2) = s(k.val,l.val) at ends
    rcases Sym2.eq_iff.mp ends with ⟨e1,e2⟩|⟨e1,e2⟩
    · rw [e1,e2] at hi
      exact ⟨i,hi⟩
    · rw [e1,e2] at hi
      exact ⟨i,hi.symm⟩
  let a₀ : κ := ⟨a,self_mem_splitSide _ a b⟩
  have conn : ∀ l : κ, Relation.ReflTransGen (fun k l => E k l ∨ E l k) a₀ l := by
    suffices key : ∀ v, ((edgeGraph (C.tree R)).deleteEdges {s(a,b)}).Reachable a v →
        ∀ hv : v ∈ splitSide (C.tree R) a b,
          Relation.ReflTransGen (fun k l => E k l ∨ E l k) a₀ ⟨v,hv⟩ by
      intro l
      exact key l.val ((mem_splitSide _).mp l.2) l.2
    intro v hv
    have h := (reachable_iff_reflTransGen a v).mp hv
    clear hv
    induction h with
    | refl => intro _; exact .refl
    | @tail u w hu huw ih =>
      intro hw
      have hu' : u ∈ splitSide (C.tree R) a b :=
        (mem_splitSide _).mpr ((reachable_iff_reflTransGen a u).mpr hu)
      have step : E ⟨u,hu'⟩ ⟨w,hw⟩ := (edgeGraph_adj.mp (deleteEdges_adj.mp huw).1).1
      exact (ih hu').tail (.inl step)
  refine (joined_iUnion A hA E hE a₀ conn).congr ?_
  ext y
  simp only [Set.mem_iUnion,A,mem_coe,Family.mem_lift,regionSide,mem_biUnion]
  constructor
  · rintro ⟨⟨i,hi⟩,v,hv,rfl⟩
    exact ⟨v,⟨i,hi,hv⟩,rfl⟩
  · rintro ⟨v,⟨i,hi,hv⟩,rfl⟩
    exact ⟨⟨i,hi⟩,v,hv,rfl⟩

variable (hs : HeadSpec hn C heads) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hc : IsMetric c)

/-- A special wall of the threshold diagram at the wall child `w = R.P` of the node `q`, split
along the child-tree edge `s(a,b)` of `R`. Side `false` is the side of `a`, side `true` the side
of `b`. The two directions are owned by `q` and have designated head `w`; `arm β v` is a label
from side `v` into the opposite side of direction `β`'s link. -/
def regionSpecial (q : (Ret d hn keep htop hsingle).Node) (w : (Ret d hn keep htop hsingle).Child q)
    (R : d.Region) (hw : w.val.val = R.P) (a b : Fin R.children.card) (hab : s(a,b) ∈ C.tree R)
    (hne : a ≠ b) (dir : Bool → Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)))
    (ho : ∀ β, (heads (dir β).1).owner = q) (hh : ∀ β, (heads (dir β).1).head (dir β).2 = w.val)
    (arm : Bool → Bool → Fin n × Fin n)
    (armIn : ∀ β v, (arm β v).1 ∈ regionSide C R (cond v b a) (cond v a b))
    (armOut : ∀ β v, (arm β v).2 ∈ (heads (dir β).1).side (!(dir β).2)) :
    Special (diagramWith hn root labels hs hn2 hT hc) where
  q := q
  w := w
  side v := ↑(Family.lift (regionSide C R (cond v b a) (cond v a b)))
  inside v y hy := by
    have h : Family.lift (regionSide C R (cond v b a) (cond v a b)) ⊆ Family.lift w.val.val := by
      rw [hw]
      exact Family.lift_sub.mpr (regionSide_sub C R _ _)
    exact h hy
  cover y hy := by
    change y ∈ Family.lift w.val.val at hy
    obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp hy
    rw [hw] at hv
    rcases mem_union.mp (regionSide_cover C R a b hv) with h|h
    · exact .inl (Family.mem_lift.mpr ⟨v,h,rfl⟩)
    · exact .inr (Family.mem_lift.mpr ⟨v,h,rfl⟩)
  separate := by
    rw [Set.disjoint_left]
    intro y h1 h2
    obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp h1
    obtain ⟨v',hv',e⟩ := Family.mem_lift.mp h2
    have := Fin.castSucc_injective _ e
    subst this
    exact Finset.disjoint_left.mp (regionSide_disjoint C R hab hne) hv' hv
  tree v := regionSide_joined hn root labels hs hT hc R _ _
  dir := dir
  owner := ho
  head β := (hh β).symm
  endpt β := ⟨(heads (dir β).1).head (!(dir β).2),(ho β) ▸ (heads (dir β).1).isChild _⟩
  other _ := rfl
  adj β := ⟨(dir β).1,ho β,!(dir β).2,rfl,by rw [Bool.not_not]; exact (hh β).symm⟩
  rev β := ⟨(dir β).1,ho β,(dir β).2,(hh β).symm,rfl⟩
  arm := arm
  armIn β v := Family.mem_lift.mpr ⟨_,armIn β v,rfl⟩
  armOut β v := Family.mem_lift.mpr ⟨_,armOut β v,rfl⟩

end Reservations.Laminar

namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

variable {n : ℕ} {I P C Aux : Type} [PartialOrder P] [Fintype P] {V : P → Type}
  {H : Cells (Cities n) V} {F : Offer n I P C} {D : Diagram F H}

/-- The auxiliary column of a special wall enters a test at its node when the inner set contains
the first direction's opposite cell and the outer set misses the second direction's. -/
theorem Special.enters_family (sps : Aux → Special D) (c : Edge n → ℝ) (a : Aux)
    {S : ∀ q, Finset (Test (V q))} {q : P} (X : ↥(S q)) (hq : q = (sps a).q)
    (hin : ∀ u ∈ D.region ((sps a).dir false).1 (!((sps a).dir false).2),
      u ∈ H.expand X.val.inside)
    (hout : ∀ u ∈ D.region ((sps a).dir true).1 (!((sps a).dir true).2),
      u ∉ H.expand X.val.outside) :
    incidence S ((F.withAux fun a => (sps a).col c).arcs H) (F.withAux fun a => (sps a).col c).target
      (.inl ⟨q,X⟩) (.inr a) = 1 :=
  incidence_aux S X a hq (hin _ ((sps a).head_mem c)) (hout _ ((sps a).tail_mem c))

end Reservations.Purchase.Offer
