import Reservations.SignedInput

/-!
# Purchase and deletion for the price-vector approach

The witness is constructed from the physical slots of the covering
solution. The first signed price-vector target is requested only on
systems constructed from feasible purchases.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open scoped Classical

def Physical.First {n : ℕ} {I K E : Type} [Fintype I] [Fintype E] {G : Groups n I K}
    (A : Physical G E) {s : Physical.Sides (I := I) (n := n)} {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis s idx) : Prop := o.system.FirstTarget

end Reservations.Cover.CycleTree

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 500000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {c : Edge n → ℝ} {x : C → ℝ} {take : Dir I ↪ Units x}
    {S : ∀ p, Finset (Test (V p))} {budget : ℝ}

def costs (F : Offer n I P C) (c : Edge n → ℝ) (j : C) := (F.buy j).value c

/-- The remaining price vectors are required only for purchases of this instance. -/
def FirstAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M)
    (s : Physical.Sides (I := I) (n := n))
    (o : CycleTree.Order (m.physical r).basis s (D.index m r)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s →
    A.First o

/-- The signed projection on the rows of every system purchased by this
instance. It is implied by `FirstAt` (see `FirstAt.toProjAt`). -/
def ProjAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M)
    (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s →
    A.SignedOK s

theorem FirstAt.toProjAt (lam : D.Nested) (est : D.FirstAt c) : D.ProjAt c := by
  intro x take M m r s A feasible bound span size del cut
  let o := D.ordered m r lam span cut
  exact A.signedOK_of_first o span cut del (est M m r s o feasible bound span size del cut)

theorem buyFirst (ok : D.Admissible) (lam : D.Nested)
    (size : Fintype.card I + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (hx : x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S))
    (hb : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2)
    (M : Packets c x take (costs F c)) (m : F.Issued M)
    (hs : Spans M.groups Set.univ) (hmin : M.groups.minimum c ≤ mu)
    (price : p*M.groups.physical c + (2-3*p)*M.groups.minimum c ≤ budget)
    (est : D.ProjAt c) : Nonempty (SignedCoverInput c budget) := by
  have full : (⟨univ,univ⟩ : Test (V D.top)) ∈ S D.top := (all _ _).mpr
    ⟨⟨⟨D.rootChild.some,mem_univ _⟩,Subset.rfl,fun _ _ _ _ => mem_univ _⟩,
      by simp [Test.wallSize]⟩
  obtain ⟨r⟩ := m.root_exists D.top D.top_out full hx hb
  let A := m.physical r
  obtain ⟨s,cut⟩ := A.exists_cuts hs size
  have hw := D.walls m r ok all hx hb
  have hd := A.basis.deletable_of_walls _ hw
  have signed := est M m r s ⟨S,all,hx⟩ hb hs size hd cut
  exact ⟨.physical A M.loopless hs M.cheapest hmin hw cut price signed⟩

#print axioms Reservations.Purchase.Offer.Diagram.buyFirst
-- Finiteness is only used in the termination measure.
set_option linter.unusedSectionVars false in
omit [Fintype I] [Fintype C] [DecidableEq I] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)] in
theorem under_root (p : P) : p ≤ D.top := by
  by_cases h : p = D.top
  · exact h.le
  obtain ⟨q,w,hw⟩ := D.above p h
  have hq : p < q := hw ▸ H.near q w
  exact hq.le.trans (under_root q)
termination_by (Finset.univ.filter fun j : P => p < j).card
decreasing_by
  apply Finset.card_lt_card
  constructor
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,lt_trans hq (mem_filter.mp ha).2⟩
  · intro sub
    exact lt_irrefl q (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ q,hq⟩))).2

variable {least : I → Edge n}

omit [Fintype I] [Fintype C] [Fintype P] [DecidableEq I] [∀ p, Fintype (V p)]
  [∀ p, DecidableEq (V p)] [PartialOrder P] in
theorem label_nonnegative (hc : IsMetric c) (good : ∀ j, (F.buy j).Good c least) (j : C) :
    0 ≤ (F.buy j).value c := by
  have hp : 0 ≤ p := by norm_num [p]
  have g := good j
  cases h : F.buy j with
  | primary _ _ => exact mul_nonneg hp (hc.nonneg _)
  | extra e =>
    cases e
    · exact mul_nonneg hp (le_refl _)
    · exact mul_nonneg hp (hc.nonneg _)
  | auxiliary A =>
    rw [h] at g
    have hq (b : Bool) : 0 ≤ A.upper b := (hc.nonneg _).trans (g b false)
    exact mul_nonneg hp (add_nonneg (hq true) (hq false))

/-- An input to the top-level reduction from the original spanning tree,
LP price estimates on comparable tests, and the signed comparison estimates. -/
theorem solveFirst (hc : IsMetric c) (ok : D.Admissible) (lam : D.Nested)
    (size : Fintype.card I + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c least) (off : ∀ i, ¬(least i).IsDiag)
    (tree : Original F.buy least Set.univ) (bound : ∑ i, c (least i) ≤ mu)
    (supply : ∀ d, ∃ j e, F.buy j = .primary d e)
    (extras : ∀ u, u ≠ Fin.last n → ∃ j e, F.buy j = .extra e ∧ F.edge j = (u,Fin.last n))
    (offer : let A := incidence S (F.arcs H) F.target
             ∀ y ∈ TDI.packing A (costs F c), Laminar y → ∃ u : C → ℝ, 0 ≤ u ∧
               (∀ i, 0 < y i → demand S i ≤ (A *ᵥ u) i) ∧
               costs F c ⬝ᵥ u + (2-3*p)*(∑ i, c (least i)) ≤ budget)
    (est : D.ProjAt c) : Nonempty (SignedCoverInput c budget) := by
  have prim (d : Dir I) : ∃ j, F.scope j = .primary d := by
    obtain ⟨j,e,h⟩ := supply d
    exact ⟨j,by simp [scope,h]⟩
  have extra (u : Cities n) (hu : u ≠ Fin.last n) :
      ∃ j, F.scope j = .extra ∧ F.edge j = (u,Fin.last n) := by
    obtain ⟨j,e,h,he⟩ := extras u hu
    exact ⟨j,by simp [scope,h],he⟩
  have outside (p : P) : Fin.last n ∉ H.node p :=
    fun h => (D.exterior _).mpr rfl ((H.order _ _).mpr (D.under_root p) h)
  have avail : ∀ i, ∃ j, incidence S (F.arcs H) F.target i j = 1 := by
    rw [F.target_eq]
    exact H.available all F.parent prim _ outside extra
  let L : Multi.Lift S (F.arcs H) F.target (Cities n) H.Index := by
    rw [F.target_eq]
    exact H.lift D.connected all F.scope F.parent D.designated F.edge D.primaries
  obtain ⟨x,hx,hb,take,M,eq,hm,em,_,_,span,hprice⟩ := purchased F.buy good off tree L
    D.connected all (label_nonnegative hc good) avail (cap := budget) offer
  have hmin : M.groups.minimum c ≤ mu := by
    change ∑ i, c (M.least i) ≤ mu
    rwa [eq]
  exact D.buyFirst ok lam size all hx hb M ⟨hm,em⟩ span hmin hprice est

end Reservations.Purchase.Offer.Diagram
#print axioms Reservations.Purchase.Offer.Diagram.solveFirst
