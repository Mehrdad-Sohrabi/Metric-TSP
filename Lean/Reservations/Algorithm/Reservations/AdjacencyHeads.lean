import Reservations.BandFamily
import Reservations.Adjacencies

/-!
# Owner, original sides and designated heads of an adjacency

For an adjacency between two original cells `A` (side `false`) and `B`
(side `true`) and a retained laminar family, `Heads` records the data that
`Diagram` asks for at that adjacency: the owner (the least retained member
containing `A ∪ B`), the two original sides, and for each side a child of
the owner inside that side. `Heads.ofAdjacency` builds them for every paid
adjacency of the bands, choosing the heads at the two ends of its cheapest
label.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap Family
open scoped Classical

variable {n : ℕ}

/-- Owner, sides and designated heads of one adjacency in a laminar family. -/
structure Heads (L : Family n) where
  side : Bool → Finset (Fin n)
  owner : L.Node
  head : Bool → L.Node
  isChild : ∀ b, head b ∈ L.children owner
  inside : ∀ b, (head b).val ⊆ side b
  within : ∀ b, side b ⊆ owner.val
  apart : Disjoint (side false) (side true)

namespace Heads
variable {L : Family n} (h : Heads L)

/-- The designated head as a child of the owner in the hierarchy `L.cells`. -/
def child (b : Bool) : L.Child h.owner := ⟨h.head b,h.isChild b⟩

theorem cells_child (b : Bool) : L.cells.child h.owner (h.child b) = h.head b := rfl

/-- Points of a head lie in its side, as `Diagram.contained` requires. -/
theorem contained (b : Bool) (v : Fin (n+1)) (hv : v ∈ L.cells.node (h.head b)) :
    v ∈ lift (h.side b) := by
  rw [L.cells_node] at hv
  obtain ⟨w,hw,rfl⟩ := mem_lift.mp hv
  exact mem_lift.mpr ⟨w,h.inside b hw,rfl⟩

/-- Points of a side lie in the owner, as `Diagram.within` requires. -/
theorem within_node (b : Bool) (v : Fin (n+1)) (hv : v ∈ lift (h.side b)) :
    v ∈ L.cells.node h.owner := by
  rw [L.cells_node]
  obtain ⟨w,hw,rfl⟩ := mem_lift.mp hv
  exact mem_lift.mpr ⟨w,h.within b hw,rfl⟩

/-- The two sides are disjoint, as `Diagram.disjoint` requires. -/
theorem lift_apart : Disjoint (lift (h.side true)) (lift (h.side false)) := by
  refine disjoint_left.mpr fun v hv hv' => ?_
  obtain ⟨w,hw,rfl⟩ := mem_lift.mp hv
  obtain ⟨w',hw',e⟩ := mem_lift.mp hv'
  rw [Fin.castSucc_inj] at e
  subst e
  exact disjoint_left.mp h.apart hw' hw

end Heads

variable {c x : Vec n}

/-- Heads of a paid adjacency in a retained subfamily of the band family, at chosen cities
`u ∈ U` and `v ∈ V` (for instance the two ends of its cheapest label). -/
theorem exists_heads_at (d : Bands c x) (hn : 0 < n)
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    (a : Grid.Adjacency d) {u v : Fin n} (hu : u ∈ a.U) (hv : v ∈ a.V) :
    ∃ h : Heads ((ofBands d hn).restrict keep htop hsingle),
      h.side false = a.U ∧ h.side true = a.V ∧ u ∈ (h.head false).val ∧ v ∈ (h.head true).val ∧
      h.owner = ((ofBands d hn).restrict keep htop hsingle).least (a.U ∪ a.V)
        ((a.parent.mem_children.mp a.left).1.nonempty.mono subset_union_left) := by
  have hne : a.U ≠ a.V := a.adjacent.ne
  have hUV : (a.U ∪ a.V).Nonempty := (a.parent.mem_children.mp a.left).1.nonempty.mono
    subset_union_left
  obtain ⟨e₀,he₀,hu₀,hi₀⟩ := head_child d hn a.parent (keep := keep) (htop := htop)
    (hsingle := hsingle) a.left a.right hne hu
  obtain ⟨e₁,he₁,hv₁,hi₁⟩ := head_child d hn a.parent (keep := keep) (htop := htop)
    (hsingle := hsingle) a.right a.left (Ne.symm hne) hv
  have key : ∀ (S T : Finset (Fin n)) (e : S = T) (hS : S.Nonempty) (hT : T.Nonempty),
      ((ofBands d hn).restrict keep htop hsingle).least S hS =
        ((ofBands d hn).restrict keep htop hsingle).least T hT := by
    intro S T e hS hT
    subst e
    rfl
  replace he₁ : e₁ ∈ ((ofBands d hn).restrict keep htop hsingle).children
      (((ofBands d hn).restrict keep htop hsingle).least (a.U ∪ a.V) hUV) := by
    convert he₁ using 3
    exact key _ _ (union_comm a.U a.V) _ _
  refine ⟨⟨fun b => if b then a.V else a.U,
    ((ofBands d hn).restrict keep htop hsingle).least (a.U ∪ a.V) hUV,
    fun b => if b then e₁ else e₀,?_,?_,?_,?_⟩,rfl,rfl,hu₀,hv₁,rfl⟩
  · intro b
    cases b
    · exact he₀
    · exact he₁
  · intro b
    cases b
    · exact hi₀
    · exact hi₁
  · intro b
    have sub := (((ofBands d hn).restrict keep htop hsingle).least_spec (a.U ∪ a.V) hUV).1
    cases b
    · exact subset_union_left.trans sub
    · exact subset_union_right.trans sub
  · exact a.sep

/-- Heads of a paid adjacency at arbitrary cities of its two sides. -/
theorem exists_heads (d : Bands c x) (hn : 0 < n)
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    (a : Grid.Adjacency d) :
    ∃ h : Heads ((ofBands d hn).restrict keep htop hsingle),
      h.side false = a.U ∧ h.side true = a.V ∧
      h.owner = ((ofBands d hn).restrict keep htop hsingle).least (a.U ∪ a.V)
        ((a.parent.mem_children.mp a.left).1.nonempty.mono subset_union_left) := by
  obtain ⟨u,hu⟩ := (a.parent.mem_children.mp a.left).1.nonempty
  obtain ⟨v,hv⟩ := (a.parent.mem_children.mp a.right).1.nonempty
  obtain ⟨h,h1,h2,_,_,h5⟩ := exists_heads_at d hn (keep := keep) (htop := htop)
    (hsingle := hsingle) a hu hv
  exact ⟨h,h1,h2,h5⟩

/-- A member of the band family strictly containing a city contains every city at distance
zero from it. -/
theorem above_free (d : Bands c x) (hn : 0 < n) {u v : Fin n} (huv : u ≠ v)
    (hz : c s(u,v) = 0) {q : Finset (Fin n)} (hq : q ∈ (ofBands d hn).sets)
    (lt : ({u} : Finset (Fin n)) ⊂ q) : ({v} : Finset (Fin n)) ⊆ q := by
  have hu : u ∈ q := lt.1 (mem_singleton_self u)
  rcases (mem_ofBands d hn).mp hq with ⟨j,hj⟩|rfl|⟨w,rfl⟩
  · have hE : s(u,v) ∈ edgeFinset n :=
      mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp huv⟩
    have hadj : (edgeGraph (d.F j)).Adj u v :=
      edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨hE,hz ▸ d.positive j⟩,huv⟩
    exact singleton_subset_iff.mpr (hj.absorb hu hadj.reachable)
  · exact subset_univ _
  · exfalso
    have e : w = u := (mem_singleton.mp hu).symm
    subst e
    exact (ne_of_ssubset lt) rfl

/-- Heads of a free adjacency on a zero-cost edge, whose original sides are its two cities. -/
theorem exists_heads_free (d : Bands c x) (hn : 0 < n)
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    {u v : Fin n} (huv : u ≠ v) (hz : c s(u,v) = 0) :
    ∃ h : Heads ((ofBands d hn).restrict keep htop hsingle),
      h.side false = {u} ∧ h.side true = {v} ∧
      h.owner = ((ofBands d hn).restrict keep htop hsingle).least ({u} ∪ {v})
        (singleton_nonempty u |>.mono subset_union_left) := by
  set L := (ofBands d hn).restrict keep htop hsingle with hL
  have hUV : (({u} : Finset (Fin n)) ∪ {v}).Nonempty := singleton_nonempty u |>.mono subset_union_left
  have lamS : ∀ (w : Fin n) (q : L.Node), q.val ⊆ {w} ∨ {w} ⊆ q.val ∨ Disjoint q.val {w} := by
    intro w q
    by_cases h : w ∈ q.val
    · exact .inr (.inl (singleton_subset_iff.mpr h))
    · exact .inr (.inr (disjoint_singleton_right.mpr h))
  have above : ∀ {a b : Fin n}, a ≠ b → c s(a,b) = 0 → ∀ q : L.Node,
      ({a} : Finset (Fin n)) ⊂ q.val → ({b} : Finset (Fin n)) ⊆ q.val :=
    fun hab hz q lt => above_free d hn hab hz ((Family.mem_restrict _).mp q.2).1 lt
  obtain ⟨e₀,he₀,hu₀⟩ := L.least_child hUV (mem_union_left _ (mem_singleton_self u))
    (mem_union_right _ (mem_singleton_self v)) huv
  have hz' : c s(v,u) = 0 := by rw [Sym2.eq_swap]; exact hz
  have key : ∀ (S T : Finset (Fin n)) (e : S = T) (hS : S.Nonempty) (hT : T.Nonempty),
      L.least S hS = L.least T hT := by
    intro S T e hS hT
    subst e
    rfl
  obtain ⟨e₁,he₁,hv₁⟩ := L.least_child hUV (mem_union_right _ (mem_singleton_self v))
    (mem_union_left _ (mem_singleton_self u)) (Ne.symm huv)
  have hi₀ := L.child_inside (A := {u}) (B := {v}) (lamS u) (above huv hz) hUV he₀
    ⟨u,mem_inter.mpr ⟨hu₀,mem_singleton_self u⟩⟩
  have hUV' : (({v} : Finset (Fin n)) ∪ {u}).Nonempty := singleton_nonempty v |>.mono subset_union_left
  have he₁' : e₁ ∈ L.children (L.least ({v} ∪ {u}) hUV') := by
    rw [key ({v} ∪ {u}) ({u} ∪ {v}) (union_comm _ _) hUV' hUV]
    exact he₁
  have hi₁ := L.child_inside (A := {v}) (B := {u}) (lamS v) (above (Ne.symm huv) hz') hUV' he₁'
    ⟨v,mem_inter.mpr ⟨hv₁,mem_singleton_self v⟩⟩
  refine ⟨⟨fun b => if b then {v} else {u},L.least ({u} ∪ {v}) hUV,
    fun b => if b then e₁ else e₀,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · intro b
    cases b
    · exact he₀
    · exact he₁
  · intro b
    cases b
    · exact hi₀
    · exact hi₁
  · intro b
    have sub := (L.least_spec ({u} ∪ {v}) hUV).1
    cases b
    · exact subset_union_left.trans sub
    · exact subset_union_right.trans sub
  · exact disjoint_singleton.mpr huv

end Reservations.Laminar
