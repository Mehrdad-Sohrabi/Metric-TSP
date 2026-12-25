import Reservations.SpecialFlows

/-!
# Auxiliary columns at a special wall, from a split of the wall

The draft's auxiliary arc at a special wall `D` joins the opposite designated
children `A_j^*`, `A_k^*` of two directions with head `D` that share a split of
`D` and have labels to both sides. This file builds such a column and its
`SplitData` from generic data, for any diagram:

* `opposite_side`: at a valid wall test whose wall child `w` misses an original
  cell owned by the test's node, the cell lies inside the inner set or outside
  the outer set. This is the `split` input of `rule_iii_advance`
  ("every disjoint original cell … stays in its component after deleting `D`").
* `Special`: a wall child `w` of `q`, a split of `w` into two joined sides
  covering it, two directions with head `w` owned by `q`, their opposite
  designated children, the virtual edges to `w`, and an arm label from each side
  to each opposite cell.
* `Special.col`: the auxiliary column. `Special.data`: its `SplitData` in the
  extended diagram. `Special.good` and `Special.upper_le` give the arm labels'
  cost bounds, and `Special.head_mem` and `Special.tail_mem` place the arc's ends
  in the two opposite cells.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

variable {n : ℕ} {I P C : Type} [PartialOrder P] [Fintype P] {V : P → Type}
  {H : Cells (Cities n) V} {F : Offer n I P C} (D : Diagram F H)

omit [Fintype P] in
/-- At a valid test of the owner of an original cell, with wall child `w` missing the cell,
the cell lies inside the inner set or outside the outer set. -/
theorem opposite_side (vir : D.Virtual) {i : I} {b : Bool} {X : Test (V (F.owner i))}
    (valid : X.Valid (D.adj (F.owner i))) {w : V (F.owner i)}
    (hwX : X.outside = insert w X.inside)
    (dis : ∀ u ∈ H.node (H.child (F.owner i) w), u ∉ D.region i b) :
    (∀ u ∈ D.region i b, u ∈ H.expand X.inside) ∨
      (∀ u ∈ D.region i b, u ∉ H.expand X.outside) := by
  by_cases hin : ∃ e ∈ X.inside, ∀ u ∈ H.node (H.child (F.owner i) e), u ∈ D.region i b
  · obtain ⟨e₀,he₀,hsub₀⟩ := hin
    left
    intro u hu
    obtain ⟨e,he⟩ := D.partition (F.owner i) ⟨w⟩ u (D.within i b u hu)
    have hue : u ∈ H.node (H.child (F.owner i) e) := (H.found _ _ _).mp he
    have hsub := vir.union i b e u hue hu
    have key : ∀ e', Relation.ReflTransGen (fun a e => D.adj (F.owner i) a e ∧
        ∀ v ∈ H.node (H.child (F.owner i) e), v ∈ D.region i b) e₀ e' → e' ∈ X.inside := by
      intro e' h
      induction h with
      | refl => exact he₀
      | tail _ step ih =>
        obtain ⟨ha,hreg⟩ := step
        have ho := valid.1.near _ ih _ ha
        rw [hwX] at ho
        rcases mem_insert.mp ho with h|h
        · exfalso
          rw [h] at hreg
          obtain ⟨v,hv⟩ := H.point (H.child (F.owner i) w)
          exact dis v hv (hreg v hv)
        · exact h
    exact H.expand_iff.mpr ⟨e,key e (vir.linked i b e₀ e hsub₀ hsub),he⟩
  · right
    push Not at hin
    intro u hu hout
    obtain ⟨e,he,hl⟩ := H.expand_iff.mp hout
    have hue : u ∈ H.node (H.child (F.owner i) e) := (H.found _ _ _).mp hl
    have hsub := vir.union i b e u hue hu
    rw [hwX] at he
    rcases mem_insert.mp he with h|h
    · rw [h] at hue
      exact dis u hue hu
    · obtain ⟨v,hv,hnot⟩ := hin e h
      exact hnot (hsub v hv)

/-- A special wall with two flexible directions on a common split. -/
structure Special where
  q : P
  w : V q
  side : Bool → Set (Cities n)
  inside : ∀ b, ∀ x ∈ side b, x ∈ H.node (H.child q w)
  cover : ∀ x ∈ H.node (H.child q w), x ∈ side false ∨ x ∈ side true
  separate : Disjoint (side true) (side false)
  tree : ∀ b, F.Joined (side b)
  dir : Bool → Dir I
  owner : ∀ b, F.owner (dir b).1 = q
  head : ∀ b, H.child q w = D.design (dir b).1 (dir b).2
  endpt : Bool → V q
  other : ∀ b, H.child q (endpt b) = D.design (dir b).1 (!(dir b).2)
  adj : ∀ b, D.adj q (endpt b) w
  rev : ∀ b, D.adj q w (endpt b)
  arm : Bool → Bool → Fin n × Fin n
  armIn : ∀ b v, (arm b v).1.castSucc ∈ side v
  armOut : ∀ b v, (arm b v).2.castSucc ∈ D.region (dir b).1 (!(dir b).2)

namespace Special
variable {D} (sp : Special D)

omit [Fintype P] in
/-- The opposite cell of a direction misses its head child. -/
theorem out_head (b : Bool) {u : Cities n} (hu : u ∈ D.region (sp.dir b).1 (!(sp.dir b).2)) :
    u ∉ H.node (H.child sp.q sp.w) := by
  intro h
  rw [sp.head b] at h
  exact Set.disjoint_left.mp (D.sides (sp.dir b).1 (sp.dir b).2) (D.contained _ _ _ h) hu

/-- Which side of the split a label's end in the wall lies on. -/
def sideOf (e : Edge n) : Bool := decide (∃ u : Fin n, u ∈ e ∧ u.castSucc ∈ sp.side true)

theorem sideOf_mk {b : Bool} {u t : Fin n} (hu : u.castSucc ∈ H.node (H.child sp.q sp.w))
    (ht : t.castSucc ∈ D.region (sp.dir b).1 (!(sp.dir b).2)) :
    sp.sideOf s(u,t) = decide (u.castSucc ∈ sp.side true) := by
  unfold sideOf
  congr 1
  apply propext
  constructor
  · rintro ⟨v,hv,hs⟩
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact hs
    · exact absurd (sp.inside true _ hs) (sp.out_head b ht)
  · intro h
    exact ⟨u,Sym2.mem_mk_left u t,h⟩

/-- The split offered by the auxiliary column. -/
def split (c : Edge n → ℝ) : Split n I where
  direction := sp.dir
  side _ e := sp.sideOf e
  label b v := s((sp.arm b v).1,(sp.arm b v).2)
  correct b v := by
    rw [sp.sideOf_mk (sp.inside v _ (sp.armIn b v)) (sp.armOut b v)]
    cases v
    · have : (sp.arm b false).1.castSucc ∉ sp.side true := fun h =>
        Set.disjoint_left.mp sp.separate h (sp.armIn b false)
      simp [this]
    · simp [sp.armIn b true]
  usable b v := by
    intro hd
    have heq := Sym2.mk_isDiag_iff.mp hd
    have h1 := sp.inside v _ (sp.armIn b v)
    rw [heq] at h1
    exact sp.out_head b (sp.armOut b v) h1
  upper b := max (c s((sp.arm b false).1,(sp.arm b false).2))
    (c s((sp.arm b true).1,(sp.arm b true).2))

/-- A city of the opposite designated child of each direction. -/
def pt (b : Bool) : Cities n := (H.point (H.child sp.q (sp.endpt b))).choose

omit [Fintype P] in
theorem pt_mem (b : Bool) : sp.pt b ∈ H.node (H.child sp.q (sp.endpt b)) :=
  (H.point (H.child sp.q (sp.endpt b))).choose_spec

/-- The auxiliary column of the special wall. -/
def col (c : Edge n → ℝ) : AuxCol n I P where
  split := sp.split c
  edge := (sp.pt false,sp.pt true)
  room := sp.q
  arm := sp.arm
  tail := fun h => (D.exterior _).mpr h ((H.order _ _).mpr (D.below _)
    ((H.order _ _).mpr (H.near sp.q (sp.endpt true)).le (sp.pt_mem true)))
  label _ _ := rfl

theorem good (c : Edge n → ℝ) (b v : Bool) :
    c ((sp.col c).split.label b v) ≤ (sp.col c).split.upper b := by
  cases v
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- With arm labels of cost at most `bound b`, the upper prices are at most `bound b`. -/
theorem upper_le (c : Edge n → ℝ) (bound : Bool → ℝ)
    (cheap : ∀ b v, c s((sp.arm b v).1,(sp.arm b v).2) ≤ bound b) (b : Bool) :
    (sp.col c).split.upper b ≤ bound b :=
  max_le (cheap b false) (cheap b true)

/-- The arc's head lies in the opposite cell of the first direction. -/
theorem head_mem (c : Edge n → ℝ) :
    (sp.col c).edge.1 ∈ D.region (sp.dir false).1 (!(sp.dir false).2) := by
  have h := sp.pt_mem false
  rw [sp.other false] at h
  exact D.contained _ _ _ h

/-- The arc's tail lies in the opposite cell of the second direction. -/
theorem tail_mem (c : Edge n → ℝ) :
    (sp.col c).edge.2 ∈ D.region (sp.dir true).1 (!(sp.dir true).2) := by
  have h := sp.pt_mem true
  rw [sp.other true] at h
  exact D.contained _ _ _ h

end Special

variable {Aux : Type} {D}

/-- The split data of the auxiliary column of a special wall, in the extended diagram whose
new columns are the columns of a family of special walls. -/
def Special.data (sps : Aux → Special D) (c : Edge n → ℝ) (a : Aux) :
    SplitData (D.withAux F (fun a => (sps a).col c)) (.inr a) ((sps a).col c).split where
  w := (sps a).w
  endpt := (sps a).endpt
  head := (H.found _ _ _).mpr ((sps a).pt_mem false)
  tail := (H.found _ _ _).mpr ((sps a).pt_mem true)
  side := (sps a).side
  inside b x hx := (H.found _ _ _).mpr ((sps a).inside b x hx)
  tree b := joined_withAux F _ ((sps a).tree b)
  separate := (sps a).separate
  adj := (sps a).adj
  rev := (sps a).rev
  assigned := (sps a).owner
  wall := (sps a).head
  other := (sps a).other
  classify := by
    rintro b (k|a') e hk
    · have hk' : F.buy k = .primary ((sps a).dir b) e := hk
      obtain ⟨h1,h2⟩ := D.eligible k ((sps a).dir b).1 ((sps a).dir b).2 e hk'
      obtain ⟨he,he'⟩ := F.primary k _ e hk'
      rw [he] at h1 h2
      have h1' : (F.old k).1.castSucc ∈ H.node (H.child (sps a).q (sps a).w) := by
        rw [(sps a).head b]
        exact h1
      have h2' : (F.old k).2.castSucc ∈ D.region ((sps a).dir b).1 (!((sps a).dir b).2) := h2
      show (F.edge k).1 ∈ (sps a).side ((sps a).sideOf e)
      rw [he,he',(sps a).sideOf_mk h1' h2']
      show (F.old k).1.castSucc ∈ (sps a).side _
      by_cases hs : (F.old k).1.castSucc ∈ (sps a).side true
      · rw [decide_eq_true hs]
        exact hs
      · rw [decide_eq_false hs]
        rcases (sps a).cover _ h1' with h|h
        · exact h
        · exact absurd h hs
    · simp [withAux] at hk
  choices b v := ⟨(sps a).armIn b v,(sps a).armOut b v⟩

end Reservations.Purchase.Offer
