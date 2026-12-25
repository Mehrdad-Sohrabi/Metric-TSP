import Reservations.WallChain
import Reservations.PurchaseGraph

/-!
# Original cells, retained children and admissible auxiliary links

All the geometric data are specified for the family of eligible labels,
before solving the LP or choosing primary occurrences. A binary join
certificate inside an original cell specializes to its tree after the
choice of distinguished primaries.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall
open scoped Classical
set_option maxHeartbeats 1200000

variable {n : ℕ} {I P C : Type} {V : P → Type} {F : Offer n I P C}

/-- A binary merger of old cells. The leaf identification and joins
are independent of the choice of a primary in each direction. -/
inductive Joined (F : Offer n I P C) : Set (Cities n) → Prop where
  | singleton (x : Cities n) : Joined F {x}
  | merge {X Y : Set (Cities n)} (i : I) (a : Joined F X) (b : Joined F Y)
      (link : ∀ j e, F.buy j = .primary (i,false) e →
        ((F.edge j).1 ∈ X ∧ (F.edge j).2 ∈ Y) ∨
        ((F.edge j).2 ∈ X ∧ (F.edge j).1 ∈ Y)) : Joined F (X ∪ Y)

variable [PartialOrder P] {H : Cells (Cities n) V}

/-- Retained nodes have their ordinary maximal children. Original
opposite cells can include several retained children. -/
structure Diagram (F : Offer n I P C) (H : Cells (Cities n) V) where
  top : P
  exterior : ∀ x, x ∉ H.node top ↔ x = Fin.last n
  above : ∀ p, p ≠ top → ∃ q d, H.child q d = p
  partition : ∀ p, Nonempty (V p) → ∀ x ∈ H.node p, ∃ d, H.locate p x = some d
  rootChild : Nonempty (V top)
  internal : ∀ p d, F.Joined {x | H.locate p x = some d}
  region : I → Bool → Set (Cities n)
  original : ∀ i b, F.Joined (region i b)
  disjoint : ∀ i, Disjoint (region i true) (region i false)
  within : ∀ i b x, x ∈ region i b → x ∈ H.node (F.owner i)
  design : I → Bool → P
  child : ∀ i b, ∃ d, H.child (F.owner i) d = design i b
  contained : ∀ i b x, x ∈ H.node (design i b) → x ∈ region i b
  eligible : ∀ j i b e, F.buy j = .primary (i,b) e →
      (F.edge j).1 ∈ H.node (design i b) ∧ (F.edge j).2 ∈ region i (!b)
  adj : ∀ p, V p → V p → Prop
  connected : ∀ p d e, Relation.ReflTransGen (adj p) d e
  virtual : ∀ p d e, adj p d e → ∃ i, F.owner i = p ∧ ∃ b,
    H.child p d = design i b ∧ H.child p e = design i (!b)

/-- A split offered for a single auxiliary arc. The upper endpoints
are the actual candidate labels from the offer. -/
structure SplitData (D : Diagram F H) (j : C) (A : Split n I) where
  w : V (F.room j)
  endpt : Bool → V (F.room j)
  head : H.locate (F.room j) (F.edge j).1 = some (endpt false)
  tail : H.locate (F.room j) (F.edge j).2 = some (endpt true)
  side : Bool → Set (Cities n)
  inside : ∀ b, ∀ x ∈ side b, H.locate (F.room j) x = some w
  tree : ∀ b, F.Joined (side b)
  separate : Disjoint (side true) (side false)
  adj : ∀ b, D.adj (F.room j) (endpt b) w
  rev : ∀ b, D.adj (F.room j) w (endpt b)
  assigned : ∀ b, F.owner (A.direction b).1 = F.room j
  wall : ∀ b, H.child (F.room j) w = D.design (A.direction b).1 (A.direction b).2
  other : ∀ b, H.child (F.room j) (endpt b) = D.design (A.direction b).1 (!(A.direction b).2)
  classify : ∀ b k e, F.buy k = .primary (A.direction b) e →
    (F.edge k).1 ∈ side (A.side b e)
  choices : ∀ b v, (F.arm j b v).1.castSucc ∈ side v ∧
    (F.arm j b v).2.castSucc ∈ D.region (A.direction b).1 (!(A.direction b).2)

def Diagram.Admissible (D : Diagram F H) : Prop :=
  ∀ j A, F.buy j = .auxiliary A → Nonempty (SplitData D j A)

namespace Diagram
variable (D : Diagram F H) {p : P} {i : I} {b : Bool} {d e : V p}

theorem sides (i : I) (b : Bool) : Disjoint (D.region i b) (D.region i (!b)) := by
  cases b
  · exact (D.disjoint i).symm
  · exact D.disjoint i

theorem point (hd : H.child p d = D.design i b) (u : Cities n) (hu : H.locate p u = some d) :
    u ∈ D.region i b :=
  D.contained _ _ _ (hd ▸ (H.found _ _ _).mp hu)

theorem off (hd : H.child p d = D.design i b) (u : Cities n) (hu : u ∈ D.region i (!b)) :
    H.locate p u ≠ some d :=
  fun h => Set.disjoint_left.mp (D.sides i b) (D.point hd u h) hu

theorem top_out (u : Cities n) : H.locate D.top u = none ↔ u = Fin.last n := by
  rw [← D.exterior]
  constructor
  · intro hu hm
    obtain ⟨d,hd⟩ := D.partition _ D.rootChild u hm
    rw [hu] at hd
    contradiction
  · intro hu
    cases hl : H.locate D.top u with
    | none => rfl
    | some j => exact False.elim (hu ((H.order _ _).mpr (H.near D.top j).le
        ((H.found _ _ _).mp hl)))

def designated (d : Dir I) : V (F.parent d) := (D.child d.1 d.2).choose

theorem primaries : H.Primaries F.scope F.parent D.designated F.edge := by
  intro j z hs
  unfold scope at hs
  cases he : F.buy j with
  | extra _ | auxiliary _ => simp [he] at hs
  | primary d l =>
    simp [he] at hs
    subst z
    rcases d with ⟨i,b⟩
    obtain ⟨hh,ht⟩ := D.eligible _ _ _ _ he
    have h := (D.child i b).choose_spec
    refine ⟨by rw [show H.child _ (D.designated (i,b)) = D.design i b from h]; exact hh,
      fun hm => D.off h _ ht ((H.found _ _ _).mpr hm),D.within _ _ _ ht⟩

end Diagram

variable [Fintype I] [Fintype C]
    {c : Edge n → ℝ} {cost : C → ℝ} {x : C → ℝ} {take : Dir I ↪ Units x}
    {M : Packets c x take cost}

omit [PartialOrder P] in
theorem Joined.tree (m : F.Issued M) (r : F.Root M) {S : Set (Cities n)} (h : F.Joined S) :
    Subtree (m.physical r).basis.left S := by
  induction h with
  | singleton x => exact .singleton x
  | merge i _ _ hl hx hy =>
    apply Subtree.merge i hx hy
    have eq : (m.physical r).basis.left i = F.edge (take (i,false)).1 :=
      m.main_eq r (i,false)
    rw [eq]
    exact hl _ _ (m.main (i,false))

namespace Diagram
variable (D : Diagram F H) (m : F.Issued M) (r : F.Root M)
    {p : P} {i : I} {b : Bool} {d e : V p}

def wing (hp : F.owner i = p) (hd : H.child p d = D.design i b)
    (he : H.child p e = D.design i (!b)) :
    (m.physical r).basis.Wing (level H D.adj p) i b d e where
  opp := D.region i (!b)
  inside := (D.original _ _).tree m r
  head := by
    have hh := (D.eligible _ _ _ _ (m.main (i,b))).1
    have eq : (m.physical r).basis.primary i b = F.edge (take (i,b)).1 := m.main_eq _ (i,b)
    rw [eq]
    exact (H.found _ _ _).mpr (hd.symm ▸ hh)
  tail := by
    have eq : (m.physical r).basis.primary i b = F.edge (take (i,b)).1 := m.main_eq _ (i,b)
    rw [eq]
    exact (D.eligible _ _ _ _ (m.main (i,b))).2
  point := D.point he _ ((level H D.adj p).located e)
  away := D.off hd
  below := fun u h => D.partition _ ⟨d⟩ u (hp ▸ D.within _ _ _ h)
  clear := by
    have eq : (m.physical r).basis.left i = F.edge (take (i,false)).1 := m.main_eq _ (i,false)
    unfold Basis.Clear
    rw [eq]
    obtain ⟨hh,ht⟩ := D.eligible _ _ _ _ (m.main (i,false))
    cases b
    · exact fun h => Set.disjoint_left.mp (D.disjoint i) h.1 (D.contained _ _ _ hh)
    · exact fun h => Set.disjoint_left.mp (D.disjoint i) ht h.2

def link (hp : F.owner i = p) (hd : H.child p d = D.design i false)
    (he : H.child p e = D.design i true) :
    (m.physical r).basis.Link (level H D.adj p) i d e where
  forward := D.wing m r hp hd he
  backward := D.wing m r hp he hd
  separate := D.disjoint i

def arm (hp : F.owner i = p) (hd : H.child p d = D.design i b)
    (he : H.child p e = D.design i (!b)) :
    (m.physical r).basis.Link (level H D.adj p) i d e ⊕
    (m.physical r).basis.Link (level H D.adj p) i e d := by
  cases b
  · exact .inl (D.link m r hp hd he)
  · exact .inr (D.link m r hp he hd)

theorem layout : Layout H D.adj (m.physical r).basis F.owner D.top (Fin.last n) := by
  refine ⟨D.exterior,D.above,D.partition,fun p d => (D.internal p d).tree m r,?_,?_,
    D.connected,fun _ _ h => Sum.inl.inj h⟩
  · intro p d e h
    obtain ⟨i,hp,b,hd,he⟩ := D.virtual p d e h
    refine ⟨i,?_⟩
    cases D.arm m r hp hd he with
    | inl z => exact .inl ⟨z⟩
    | inr z => exact .inr ⟨z⟩
  · intro i
    obtain ⟨d,hd⟩ := D.child i false
    obtain ⟨e,he⟩ := D.child i true
    exact ⟨d,e,⟨D.link m r rfl hd he⟩⟩

def spoke (a : Units x) {A : Split n I} (ha : F.buy a.1 = .auxiliary A)
    (s : SplitData D a.1 A) (b : Bool) :
    (m.physical r).basis.Spoke (level H D.adj (F.room a.1)) s.w (s.endpt b) s.side where
  i := (A.direction b).1
  b := (A.direction b).2
  entry := D.wing m r (s.assigned b) (s.wall b) (s.other b)
  arm := D.arm m r (s.assigned b) (s.wall b) (s.other b)
  adj := s.adj b
  adj' := s.rev b
  p := A.side b (M.main (A.direction b))
  main := by
    rw [m.main_eq]
    exact s.classify b _ _ (m.main (A.direction b))
  extra := Physical.liftPair (F.arm a.1 b (!(A.side b (M.main (A.direction b)))))
  bought := m.bought r a ha b
  other := (s.choices _ _).1
  tail := (s.choices _ _).2

def auxiliary (a : Units x) {A : Split n I} (ha : F.buy a.1 = .auxiliary A)
    (s : SplitData D a.1 A) :
    (m.physical r).basis.Auxiliary (level H D.adj (F.room a.1))
      (s.endpt false) (s.endpt true) where
  wall := s.w
  side := s.side
  sub := s.inside
  tree b := (s.tree b).tree m r
  split := s.separate
  first := D.spoke m r a ha s false
  second := D.spoke m r a ha s true

theorem origins (ok : D.Admissible) :
    Origins H D.adj (m.physical r).basis F.owner (F.arcs H) x := by
  intro p a d t h
  obtain ⟨sc,head,tail⟩ := unpack h
  cases ha : F.buy a.1 with
  | extra l =>
    have f := m.unkept a (by rw [target,ha]; rfl) false
    exact .extra _ (m.ordinary r a f (by simp [ha])) head tail
  | primary z l =>
    by_cases f : free take (a,false)
    · exact .extra _ (m.ordinary r a f (by simp [ha])) head tail
    unfold free at f
    push Not at f
    obtain ⟨k,hk⟩ := f
    have eq : a = take k := congrArg Prod.fst hk
    subst a
    have ne : F.owner k.1 ≠ p := by
      simp [scope,m.main,Scope.counts,parent] at sc
      exact Ne.symm sc
    exact .primary k.1 k.2 ne (by rw [m.main_eq]; exact head) (by rw [m.main_eq]; exact tail)
  | auxiliary A =>
    have eq : p = F.room a.1 := by simpa [scope,ha,Scope.counts] using sc
    subst p
    obtain ⟨s⟩ := ok _ _ ha
    have hd := Option.some.inj (head.symm.trans s.head)
    subst d
    exact .auxiliary _ (tail.symm.trans s.tail) (D.auxiliary m r a ha s)

variable [Fintype P] [DecidableEq I] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))}

theorem walls (ok : D.Admissible) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (hx : x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S))
    (hb : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) :
    (m.physical r).basis.WallCertificate (Fin.last n) :=
  (D.layout m r).certificate all hx hb (D.origins m r ok)

theorem deleted (ok : D.Admissible) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (hx : x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S))
    (hb : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) :
    (m.physical r).basis.Deletable :=
  (m.physical r).basis.deletable_of_walls _ (D.walls m r ok all hx hb)

end Diagram
end Reservations.Purchase.Offer
#print axioms Reservations.Purchase.Offer.Diagram.deleted
