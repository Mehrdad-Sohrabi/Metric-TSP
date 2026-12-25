import CloudFlexActive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Computing every wall split from a child tree

Both orientations of each child-tree edge are listed. Removing that
edge and taking at most m passes over the m children recovers one side.
A second pass from the other endpoint gives the opposite side.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SimpleGraph SmallCut
set_option maxHeartbeats 1000000

abbrev Index := ℕ × ℕ
abbrev Tree := Cells × List Index

def adjacent (E : List Index) (a : Index) (u v : ℕ) : Bool :=
  E.contains (u,v) && ((u,v) != a && (v,u) != a)

def visited (E : List Index) (a : Index) (L : Cell) (u : ℕ) : Bool :=
  L.contains u || !((L.filter (adjacent E a u)).isEmpty)

def advance (H : Tree) (a : Index) (L : Cell) : Cell :=
  (List.range H.1.length).filter (visited H.2 a L)

def layer (H : Tree) (a : Index) (r k : ℕ) :=
  (advance H a)^[k] [r]

def half (H : Tree) (a : Index) : Cell :=
  ((layer H a a.1 H.1.length).map fun i => H.1.getD i []).flatten

def cut (H : Tree) (a : Index) : Split :=
  (a,half H a,half H a.swap)

def cuts (H : Tree) := H.2.map (cut H)

variable {n m : ℕ} {H : Tree} {G : SimpleGraph (Fin m)} {a : Index}

lemma visited_iff (E : List Index) (a : Index) (L : Cell) (i : ℕ) :
    visited E a L i = true ↔ i ∈ L ∨ ∃ j ∈ L, adjacent E a i j = true := by
  simp only [visited,Bool.or_eq_true,List.contains_iff_mem,Bool.not_eq_true',
    ← Bool.not_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff]
  simp

lemma layer_bound (hm : H.1.length = m) {r : Fin m} {k i : ℕ}
    (h : i ∈ layer H a r.val k) : i < m := by
  cases k with
  | zero =>
    have he : i = r.val := List.mem_singleton.mp h
    exact he.symm ▸ r.isLt
  | succ k =>
    rw [layer,Function.iterate_succ_apply',advance,List.mem_filter,List.mem_range,hm] at h
    exact h.1

lemma layer_iff (hm : H.1.length = m)
    (hadj : ∀ i j : Fin m, adjacent H.2 a i.val j.val = true ↔ G.Adj i j)
    (r v : Fin m) (k : ℕ) :
    v.val ∈ layer H a r.val k ↔ ∃ w : G.Walk v r, w.length ≤ k := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro h
      have he : v = r := Fin.ext (List.mem_singleton.mp h)
      subst v
      exact ⟨Walk.nil,le_rfl⟩
    · rintro ⟨w,h⟩
      cases w with
      | nil => exact List.mem_singleton.mpr rfl
      | cons _ _ => simp at h
  | succ k ih =>
    rw [layer,Function.iterate_succ_apply',advance,List.mem_filter,List.mem_range,hm,
      and_iff_right v.isLt,visited_iff]
    constructor
    · rintro (h|⟨u,hu,he⟩)
      · obtain ⟨w,hw⟩ := (ih v).mp h
        exact ⟨w,hw.trans (Nat.le_succ k)⟩
      let z : Fin m := ⟨u,layer_bound hm (r:=r) (k:=k) (a:=a) hu⟩
      obtain ⟨w,hw⟩ := (ih z).mp hu
      exact ⟨Walk.cons ((hadj v z).mp he) w,Nat.succ_le_succ hw⟩
    · rintro ⟨w,h⟩
      cases w with
      | nil => exact .inl ((ih _).mpr ⟨Walk.nil,Nat.zero_le _⟩)
      | @cons _ z _ h' w =>
        exact .inr ⟨z.val,(ih z).mpr ⟨w,Nat.le_of_succ_le_succ h⟩,(hadj _ _).mpr h'⟩

lemma reached (hm : H.1.length = m)
    (hadj : ∀ i j : Fin m, adjacent H.2 a i.val j.val = true ↔ G.Adj i j)
    (r v : Fin m) :
    v.val ∈ layer H a r.val H.1.length ↔ G.Reachable r v := by
  rw [hm,layer_iff hm hadj]
  constructor
  · exact fun ⟨w,_⟩ => w.reachable.symm
  intro h
  obtain ⟨w,hw⟩ := h.symm.exists_isPath
  have hlen := hw.length_lt
  rw [Fintype.card_fin] at hlen
  exact ⟨w,hlen.le⟩

variable {c x : Vec n} {d : Bands c x} {C : ChildTrees d} {R : d.Region}

/-- A list representation of the child labels and the oriented tree edges. -/
structure TreeFor (C : ChildTrees d) (R : d.Region) (H : Tree) : Prop where
  size : H.1.length = R.children.card
  labels : ∀ i : Fin R.children.card, members n (H.1.getD i.val []) = R.kid i
  listed : ∀ p ∈ H.2, ∃ i j : Fin R.children.card,
    p = (i.val,j.val) ∧ s(i,j) ∈ C.tree R ∧ i ≠ j
  complete : ∀ i j : Fin R.children.card, s(i,j) ∈ C.tree R → i ≠ j → (i.val,j.val) ∈ H.2

theorem TreeFor.mem_iff (h : TreeFor C R H) (i j : Fin R.children.card) :
    (i.val,j.val) ∈ H.2 ↔ s(i,j) ∈ C.tree R ∧ i ≠ j := by
  constructor
  · intro he
    obtain ⟨u,v,eq,hu⟩ := h.listed _ he
    have hu' : i = u := Fin.ext (Prod.mk.inj eq).1
    have hv' : j = v := Fin.ext (Prod.mk.inj eq).2
    exact hu'.symm ▸ hv'.symm ▸ hu
  exact fun he => h.complete i j he.1 he.2

theorem TreeFor.adj_iff (h : TreeFor C R H) (a b i j : Fin R.children.card) :
    adjacent H.2 (a.val,b.val) i.val j.val = true ↔
      ((edgeGraph (C.tree R)).deleteEdges {s(a,b)}).Adj i j := by
  simp only [adjacent,Bool.and_eq_true,List.contains_iff_mem,h.mem_iff,bne_iff_ne,
    deleteEdges_adj,edgeGraph_adj,Set.mem_singleton_iff,Sym2.eq_iff,
    ne_eq,Prod.mk.injEq,Fin.ext_iff,not_or]
  tauto

theorem TreeFor.half_eq (h : TreeFor C R H) (a b : Fin R.children.card) :
    members n (half H (a.val,b.val)) = regionSide C R a b := by
  ext v
  rw [mem_members,half,List.mem_flatten,regionSide,mem_biUnion]
  constructor
  · rintro ⟨L,hL,hv⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hL
    let j : Fin R.children.card := ⟨i,layer_bound h.size (r:=a) hi⟩
    refine ⟨j,(mem_splitSide _).mpr ((reached h.size (h.adj_iff a b) a j).mp hi),?_⟩
    rw [← h.labels,mem_members]
    exact hv
  · rintro ⟨i,hi,hv⟩
    rw [← h.labels,mem_members] at hv
    exact ⟨_,List.mem_map.mpr ⟨i.val,(reached h.size (h.adj_iff a b) a i).mpr
      ((mem_splitSide _).mp hi),rfl⟩,hv⟩

theorem cuts_spec (h : TreeFor C R H) : Cuts C R.P (cuts H) := by
  constructor
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨a,b,rfl,he,hne⟩ := h.listed p hp
    exact ⟨⟨R,rfl,a,b,he,hne⟩,rfl,h.half_eq a b,h.half_eq b a⟩
  · rintro ⟨R',hR,a,b,he,hne⟩
    have e : R' = R := Bands.Region.P_injective hR
    subst R'
    exact ⟨cut H (a.val,b.val),List.mem_map.mpr ⟨_,h.complete a b he hne,rfl⟩,
      rfl,h.half_eq a b,h.half_eq b a⟩

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.cuts_spec
