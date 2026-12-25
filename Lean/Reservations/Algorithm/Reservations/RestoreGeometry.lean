import Reservations.SweepChoice
import Reservations.ScanQuote

/-!
# Where a lost contribution can have its tail

The covering section builds a virtual tree `T_P` at every retained node.
Three of its properties are used below and are recorded in `Diagram.Virtual`:
each adjacency gives a virtual edge between its two designated children,
each original cell is a union of children of its owner, and those children
are connected inside the cell.

A positive wall row loses only primary portions owned by its node. Such a
portion has its designated head inside the inner set and its actual tail
outside the outer set. The wall then lies inside the original tail cell,
which proves the first sentence of the restoration step in
`Notes/Walls.md`. Two lost portions of one row therefore have nested
tail cells.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1600000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V}

/-- The properties of the virtual trees used by the restoration argument. -/
structure Diagram.Virtual (D : Diagram F H) : Prop where
  edge : ∀ i b, D.adj (F.owner i) (D.designated (i,b)) (D.designated (i,!b))
  union : ∀ i b (e : V (F.owner i)) u, u ∈ H.node (H.child (F.owner i) e) →
    u ∈ D.region i b → ∀ v ∈ H.node (H.child (F.owner i) e), v ∈ D.region i b
  linked : ∀ i b (e₁ e₂ : V (F.owner i)),
    (∀ v ∈ H.node (H.child (F.owner i) e₁), v ∈ D.region i b) →
    (∀ v ∈ H.node (H.child (F.owner i) e₂), v ∈ D.region i b) →
    Relation.ReflTransGen (fun a e => D.adj (F.owner i) a e ∧
      ∀ v ∈ H.node (H.child (F.owner i) e), v ∈ D.region i b) e₁ e₂

namespace PrimaryFlow
variable {x c : Edge n → ℝ} {s : I → ℝ} [Fintype I] (A : PrimaryFlow F x c s)
   (D : Diagram F H)

/-- A primary pool lives on its designated head cell and its original tail cell. -/
theorem support {d : Dir I} {h t : Cities n} (pos : A.a d h t ≠ 0) :
    h ∈ H.node (D.design d.1 d.2) ∧ t ∈ D.region d.1 (!d.2) := by
  obtain ⟨j,hs,he⟩ := A.prim d h t pos
  unfold scope at hs
  cases hb : F.buy j with
  | extra _ => simp [hb] at hs
  | auxiliary _ => simp [hb] at hs
  | primary d' e =>
    have hd : d' = d := by simpa [hb] using hs
    subst hd
    obtain ⟨h1,h2⟩ := D.eligible j d'.1 d'.2 e hb
    rw [he] at h1 h2
    exact ⟨h1,h2⟩

omit [Fintype I] in
theorem walls_one {q : P} {X : Test (V q)} (ok : X.Valid (D.adj q)) (one : X.wallSize = 1)
    {w : V q} (hw : w ∈ X.outside) (hwi : w ∉ X.inside) :
    ∀ e ∈ X.outside, e ≠ w → e ∈ X.inside := by
  intro e he ne
  by_contra hn
  have sub : ({e,w} : Finset (V q)) ⊆ X.outside \ X.inside := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact mem_sdiff.mpr ⟨he,hn⟩
    · rw [mem_singleton.mp ha]
      exact mem_sdiff.mpr ⟨hw,hwi⟩
  have hc := card_le_card sub
  rw [card_pair ne,card_sdiff_of_subset ok.1.sub] at hc
  unfold Test.wallSize at one
  omega

omit [Fintype I] [PartialOrder P] in
theorem wall_exists {q : P} {X : Test (V q)} (one : X.wallSize = 1) :
    ∃ w, w ∈ X.outside ∧ w ∉ X.inside := by
  by_contra! h
  have sub : X.outside ⊆ X.inside := fun e he => h e he
  have eq := card_le_card sub
  unfold Test.wallSize at one
  omega

variable [DecidableEq I]

/-- The wall of a positive restoration lies inside the original tail cell. -/
theorem wall_inside (vir : D.Virtual) {q : P} {X : Test (V q)} (ok : X.Valid (D.adj q))
    (one : X.wallSize = 1) {w : V q} (hw : w ∈ X.outside) (hwi : w ∉ X.inside)
    {l : LabelPart n I} (hl : l ∈ A.losses H X) {v : Cities n}
    (hv : v ∈ H.node (H.child q w)) : v ∈ D.region l.1.1 (!l.1.2) := by
  obtain ⟨⟨i,b⟩,h,t⟩ := l
  obtain ⟨pos,own,hh,ht⟩ := (mem_filter.mp hl).2
  have hq : q = F.owner i := (mem_filter.mp own).2
  subst hq
  dsimp only
  obtain ⟨hd,tU⟩ := A.support D (d := (i,b)) (ne_of_gt pos)
  have c₀ : H.child (F.owner i) (D.designated (i,b)) = D.design i b :=
    (D.child i b).choose_spec
  have c₁ : H.child (F.owner i) (D.designated (i,!b)) = D.design i (!b) :=
    (D.child i (!b)).choose_spec
  have in₀ : D.designated (i,b) ∈ X.inside := by
    obtain ⟨e,he,hloc⟩ := H.expand_iff.mp hh
    have hl₀ : H.locate (F.owner i) h = some (D.designated (i,b)) :=
      (H.found _ _ _).mpr (c₀ ▸ hd)
    rw [hl₀] at hloc
    cases hloc
    exact he
  have only := walls_one D ok one hw hwi
  by_contra hv'
  have miss : ∀ u ∈ H.node (H.child (F.owner i) w), u ∉ D.region i (!b) :=
    fun u hu hr => hv' (vir.union i (!b) w u hu hr v hv)
  have notw : ∀ e : V (F.owner i),
      (∀ u ∈ H.node (H.child (F.owner i) e), u ∈ D.region i (!b)) → e ≠ w := by
    rintro e he rfl
    obtain ⟨u,hu⟩ := H.point (H.child (F.owner i) e)
    exact miss u hu (he u hu)
  obtain ⟨et,het⟩ := D.partition (F.owner i) ⟨D.designated (i,b)⟩ t (D.within _ _ _ tU)
  have etU : ∀ u ∈ H.node (H.child (F.owner i) et), u ∈ D.region i (!b) :=
    vir.union i (!b) et t ((H.found _ _ _).mp het) tU
  have d₁U : ∀ u ∈ H.node (H.child (F.owner i) (D.designated (i,!b))), u ∈ D.region i (!b) := by
    intro u hu
    rw [c₁] at hu
    exact D.contained _ _ _ hu
  have start : D.designated (i,!b) ∈ X.inside :=
    only _ (ok.1.near _ in₀ _ (vir.edge i b)) (notw _ d₁U)
  have reach : ∀ e, Relation.ReflTransGen (fun a e => D.adj (F.owner i) a e ∧
      ∀ v ∈ H.node (H.child (F.owner i) e), v ∈ D.region i (!b)) (D.designated (i,!b)) e →
      e ∈ X.inside := by
    intro e p
    induction p with
    | refl => exact start
    | tail _ step ih => exact only _ (ok.1.near _ ih _ step.1) (notw _ step.2)
  exact ht (H.expand_iff.mpr ⟨et,ok.1.sub (reach et (vir.linked i (!b) _ et d₁U etU)),het⟩)

/-- Every point outside the inner set but inside the outer set of a positive wall row
lies in the original tail cell of each lost portion. -/
theorem outer_inside (vir : D.Virtual) {q : P} {X : Test (V q)} (ok : X.Valid (D.adj q))
    (one : X.wallSize = 1) {l : LabelPart n I} (hl : l ∈ A.losses H X) {v : Cities n}
    (hv : v ∈ H.expand X.outside) (hn : v ∉ H.expand X.inside) :
    v ∈ D.region l.1.1 (!l.1.2) := by
  obtain ⟨w,hw,hwv⟩ := H.expand_iff.mp hv
  have hwi : w ∉ X.inside := fun h => hn (H.expand_iff.mpr ⟨w,h,hwv⟩)
  exact A.wall_inside D vir ok one hw hwi hl ((H.found _ _ _).mp hwv)

/-- Two portions lost at one positive wall row have nested original tail cells. -/
theorem tails_nested (vir : D.Virtual) (lam : D.Nested) {q : P} {X : Test (V q)}
    (ok : X.Valid (D.adj q)) (one : X.wallSize = 1) {l k : LabelPart n I}
    (hl : l ∈ A.losses H X) (hk : k ∈ A.losses H X) :
    D.region l.1.1 (!l.1.2) ⊆ D.region k.1.1 (!k.1.2) ∨
      D.region k.1.1 (!k.1.2) ⊆ D.region l.1.1 (!l.1.2) := by
  obtain ⟨w,hw,hwi⟩ := wall_exists one
  obtain ⟨u,hu⟩ := H.point (H.child q w)
  exact lam _ _ _ _ u (A.wall_inside D vir ok one hw hwi hl hu)
    (A.wall_inside D vir ok one hw hwi hk hu)

end PrimaryFlow
end Reservations.Purchase.Offer
