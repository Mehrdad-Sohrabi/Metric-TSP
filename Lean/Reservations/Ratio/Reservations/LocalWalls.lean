import Reservations.Cover

/-!
# Connectivity inside original cells and through a split wall

The physical tree edge of group i faces the first designated child.
Its partner faces the other child. Neither tail is required to lie in
the designated child on its side.
-/
noncomputable section
namespace Reservations.Cover
open scoped Classical
variable {U I J D : Type}

inductive Subtree (t : I → U × U) : Set U → Prop where
  | singleton (v : U) : Subtree t {v}
  | merge {X Y : Set U} (i : I) (left : Subtree t X) (right : Subtree t Y)
      (link : (t i).1 ∈ X ∧ (t i).2 ∈ Y ∨ (t i).2 ∈ X ∧ (t i).1 ∈ Y) :
      Subtree t (X ∪ Y)

theorem Subtree.holds {R : U → U → Prop} (hR : Equivalence R)
    {t : I → U × U} {S : Set U} (h : Subtree t S)
    (ok : ∀ i, (t i).1 ∈ S → (t i).2 ∈ S → R (t i).1 (t i).2) :
    ∀ x ∈ S, ∀ y ∈ S, R x y := by
  induction h with
  | singleton v =>
    intro x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    exact hR.refl v
  | @merge X Y i _ _ join hx hy =>
    specialize hx (fun j ha hb => ok j (.inl ha) (.inl hb))
    specialize hy (fun j ha hb => ok j (.inr ha) (.inr hb))
    obtain ⟨u,hu,v,hv,uv⟩ : ∃ u ∈ X, ∃ v ∈ Y, R u v := by
      rcases join with ⟨hu,hv⟩|⟨hv,hu⟩
      · exact ⟨_,hu,_,hv,ok i (.inl hu) (.inr hv)⟩
      · exact ⟨_,hv,_,hu,hR.symm (ok i (.inr hu) (.inl hv))⟩
    intro x hx' y hy'
    rcases hx' with ha|ha <;> rcases hy' with hb|hb
    · exact hx x ha y hb
    · exact hR.trans (hx x ha u hu) (hR.trans uv (hy v hv y hb))
    · exact hR.trans (hy x ha v hv) (hR.trans (hR.symm uv) (hx u hu y hb))
    · exact hy x ha y hb

namespace Basis
variable (B : Basis U I J)

abbrev left (i : I) := B.tree (some i)
abbrev right (i : I) := B.chord (B.partner i)

def primary (i : I) (b : Bool) : U × U := if b then B.right i else B.left i

def Extra (e : U × U) : Prop :=
  e = B.tree none ∨ ∃ j, (∀ i, j ≠ B.partner i) ∧ e = B.chord j

def Clear (g : I) (S : Set U) : Prop := ¬ ((B.left g).1 ∈ S ∧ (B.left g).2 ∈ S)

theorem clear_one {S T : Set U} (g : I) (sep : Disjoint S T) : B.Clear g S ∨ B.Clear g T := by
  by_cases h : (B.left g).1 ∈ S
  · exact .inr (fun ht => Set.disjoint_left.mp sep h ht.1)
  · exact .inl (fun hs => h hs.1)

theorem intact {g : I} {S : Set U} (h : Subtree B.left S) (clear : B.Clear g S) :
    ∀ x ∈ S, ∀ y ∈ S, B.reaches g x y := by
  apply h.holds (B.equivalence g)
  intro i ha hb
  have ne : i ≠ g := by rintro rfl; exact clear ⟨ha,hb⟩
  exact Relation.ReflTransGen.single (.inl ⟨some i,by simpa using ne,.inl rfl⟩)

theorem primary_live (inj : Function.Injective B.partner) {g i : I} (b : Bool) (hne : i ≠ g) :
    B.reaches g (B.primary i b).1 (B.primary i b).2 := by
  apply Relation.ReflTransGen.single
  cases b
  · exact .inl ⟨some i,by simpa using hne,.inl rfl⟩
  · exact .inr ⟨B.partner i,fun h => hne (inj h),.inl rfl⟩

theorem extra_live (g : I) {e} (h : B.Extra e) : B.reaches g e.1 e.2 := by
  apply Relation.ReflTransGen.single
  rcases h with rfl|⟨j,hj,rfl⟩
  · exact .inl ⟨none,nofun,.inl rfl⟩
  · exact .inr ⟨j,hj g,.inl rfl⟩

variable (L : Level U D)
structure Wing (i : I) (b : Bool) (d e : D) where
  opp : Set U
  inside : Subtree B.left opp
  head : L.part (B.primary i b).1 = some d
  tail : (B.primary i b).2 ∈ opp
  point : L.point e ∈ opp
  away : ∀ x ∈ opp, L.part x ≠ some d
  below : ∀ x ∈ opp, ∃ a, L.part x = some a
  clear : B.Clear i opp

structure Link (i : I) (d e : D) where
  forward : B.Wing L i false d e
  backward : B.Wing L i true e d
  separate : Disjoint forward.opp backward.opp

def ChildLive (g : I) (d : D) : Prop :=
  ∀ x, L.part x = some d → B.reaches g (L.point d) x

variable {B L} {i g : I} {b : Bool} {d e : D}

theorem Wing.connect (w : B.Wing L i b d e) (inj : Function.Injective B.partner)
    (ne : i ≠ g) (live : B.ChildLive L g d) (clear : B.Clear g w.opp) :
    B.reaches g (L.point d) (L.point e) :=
  (B.equivalence g).trans (live _ w.head) ((B.equivalence g).trans
    (B.primary_live inj b ne) (B.intact w.inside clear _ w.tail _ w.point))

theorem Link.connect (a : B.Link L i d e) (inj : Function.Injective B.partner)
    (ne : i ≠ g) (ld : B.ChildLive L g d) (le : B.ChildLive L g e) :
    B.reaches g (L.point d) (L.point e) := by
  rcases B.clear_one g a.separate with ha|hb
  · exact a.forward.connect inj ne ld ha
  · exact (B.equivalence g).symm (a.backward.connect inj ne le hb)

theorem Link.children (a : B.Link L g d e)
    (sub : ∀ j, Subtree B.left {x | L.part x = some j}) :
    ∀ j, B.ChildLive L g j := by
  intro j
  have clear : B.Clear g {x | L.part x = some j} := by
    rintro ⟨(hx : L.part (B.left g).1 = some j),(hy : L.part (B.left g).2 = some j)⟩
    have eq := Option.some.inj (hx.symm.trans a.forward.head)
    exact a.forward.away _ a.forward.tail (hy.trans (congrArg some eq))
  exact B.intact (sub j) clear _ (L.located j)

/-- Each side gets either the indicated primary or the distinct purchased extra. -/
structure Spoke (B : Basis U I J) (L : Level U D) (w d : D) (side : Bool → Set U) where
  i : I
  b : Bool
  entry : B.Wing L i b w d
  arm : B.Link L i w d ⊕ B.Link L i d w
  adj : L.adj d w
  adj' : L.adj w d
  p : Bool
  main : (B.primary i b).1 ∈ side p
  extra : U × U
  bought : B.Extra extra
  other : extra.1 ∈ side (!p)
  tail : extra.2 ∈ entry.opp

variable {w : D} {side : Bool → Set U}

/-- Above the owner the deleted tree edge is entirely inside the wall.
Every spoke can still reach both sides of the split. -/
theorem Spoke.both (a : B.Spoke L w d side) (inj : Function.Injective B.partner)
    (ne : a.i ≠ g) (hw : L.part (B.left g).1 = some w) :
    ∀ p, ∃ u ∈ side p, B.reaches g (L.point d) u := by
  have clear : B.Clear g a.entry.opp := fun h => a.entry.away _ h.1 hw
  have hi := B.intact a.entry.inside clear _ a.entry.point
  have hr := B.equivalence g
  intro p
  by_cases h : p = a.p
  · subst p
    exact ⟨_,a.main,hr.trans (hi _ a.entry.tail) (hr.symm (B.primary_live inj a.b ne))⟩
  have h' : p = !a.p := by cases p <;> cases hp : a.p <;> simp_all
  rw [h']
  exact ⟨_,a.other,hr.trans (hi _ a.tail) (hr.symm (B.extra_live g a.bought))⟩

theorem Spoke.owner (a : B.Spoke L w d side) (inj : Function.Injective B.partner)
    (sub : ∀ p, ∀ x ∈ side p, L.part x = some w) (live : ∀ j, B.ChildLive L g j) :
    B.reaches g (L.point d) (L.point w) := by
  have hr := B.equivalence g
  by_cases h : a.i = g
  · have clear : B.Clear g a.entry.opp := h ▸ a.entry.clear
    have hi := B.intact a.entry.inside clear _ a.entry.point _ a.tail
    exact hr.trans hi (hr.symm (hr.trans (live w _ (sub _ _ a.other))
      (B.extra_live g a.bought)))
  rcases a.arm with z|z
  · exact hr.symm (z.connect inj h (live w) (live d))
  · exact z.connect inj h (live d) (live w)

structure Auxiliary (B : Basis U I J) (L : Level U D) (d e : D) where
  wall : D
  side : Bool → Set U
  sub : ∀ b, ∀ x ∈ side b, L.part x = some wall
  tree : ∀ b, Subtree B.left (side b)
  split : Disjoint (side true) (side false)
  first : B.Spoke L wall d side
  second : B.Spoke L wall e side

theorem Auxiliary.forces (a : B.Auxiliary L d e) {W : Set D} (inner : L.Inner w W)
    (hd : d ∈ W) (out : e ≠ w ∧ e ∉ W) : a.wall = w := by
  by_contra h
  have hw := inner.2.2 _ hd _ a.first.adj h
  exact out.2 (inner.2.2 _ hw _ a.second.adj' out.1)

theorem Auxiliary.above (a : B.Auxiliary L d e) (inj : Function.Injective B.partner)
    (hi : a.first.i ≠ g) (hj : a.second.i ≠ g) (hw : L.part (B.left g).1 = some a.wall) :
    B.reaches g (L.point d) (L.point e) := by
  apply auxiliary_connects (B.equivalence g) a.side (a.first.both inj hi hw)
    (a.second.both inj hj hw)
  rcases B.clear_one g a.split with h|h
  · exact ⟨true,B.intact (a.tree true) h⟩
  · exact ⟨false,B.intact (a.tree false) h⟩

theorem Auxiliary.owner (a : B.Auxiliary L d e) (inj : Function.Injective B.partner)
    (live : ∀ j, B.ChildLive L g j) : B.reaches g (L.point d) (L.point e) :=
  (B.equivalence g).trans (a.first.owner inj a.sub live)
    ((B.equivalence g).symm (a.second.owner inj a.sub live))

end Basis
end Reservations.Cover
#print axioms Reservations.Cover.Basis.Auxiliary.above
#print axioms Reservations.Cover.Basis.Auxiliary.owner
