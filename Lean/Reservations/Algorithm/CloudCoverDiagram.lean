import CloudCoverSelect
import Reservations.SignedPurchase

/-! The computed physical purchases satisfy the same estimates as the
abstract purchase lemma. In particular the estimate applies to the
specific primary designations returned by the list program. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi Wall SmallCut Hierarchy
open TSPGap Purchase Purchase.Offer Purchase.Offer.Diagram
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
variable {n : ℕ} {I P C : Type} [PartialOrder P] [DecidableEq P] {V : P → Type}
  {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
  [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
  [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
  {c : Edge n → ℝ} {S : ∀ p, Finset (Test (V p))} {budget : ℝ}
  {least : I → Edge n} {xs : List ℚ} {u : P → ℕ} {d : Dir I → ℕ} {r : ∀ p, V p → ℕ}

def diagramPlans (a : C ≃ Fin xs.length) (u : P → ℕ) (d : Dir I → ℕ) (r : ∀ p, V p → ℕ) :=
  plans H a Fin.val u d r D.adj F.scope F.parent F.edge

theorem diagram_book {solve : Solver} (hs : Exact solve)
    (hc : IsMetric c) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c least) (off : ∀ i, ¬(least i).IsDiag)
    (tree : Original F.buy least Set.univ)
    (supply : ∀ t, ∃ j e, F.buy j = .primary t e)
    (extras : ∀ v, v ≠ Fin.last n → ∃ j e, F.buy j = .extra e ∧ F.edge j = (v,Fin.last n))
    (offer : let A := incidence S (F.arcs H) F.target
             ∀ y ∈ TDI.packing A (costs F c), Laminar y → ∃ w : C → ℝ, 0 ≤ w ∧
               (∀ i, 0 < y i → demand S i ≤ (A *ᵥ w) i) ∧
               costs F c ⬝ᵥ w + (2-3*p)*(∑ i, c (least i)) ≤ budget)
    (a : C ≃ Fin xs.length) (prices : readCopies a xs = costs F c)
    (hu : Function.Injective u) (hd : Function.Injective d) (hr : ∀ p, Function.Injective (r p)) :
    let out := book solve (diagramPlans D a u d r,xs)
    let x := readCopies a out.1
    x ∈ instanceSet S (F.arcs H) F.target ∧ Digits x ∧
      ∃ (take : Dir I ↪ Units x) (M : Packets c x take (costs F c)),
        (∀ t, (take t).2.val = 0) ∧
        out.2 = (univ : Finset (Dir I)).toList.map (fun t => (d t+1,(a (take t).1).val)) ∧
        M.least = least ∧ F.Issued M ∧ Spans M.groups Set.univ ∧
        p*M.groups.physical c + (2-3*p)*M.groups.minimum c ≤ budget := by
  have prim (t : Dir I) : ∃ j, F.scope j = .primary t := by
    obtain ⟨j,e,h⟩ := supply t
    exact ⟨j,by simp [scope,h]⟩
  have extra (v : Cities n) (hv : v ≠ Fin.last n) :
      ∃ j, F.scope j = .extra ∧ F.edge j = (v,Fin.last n) := by
    obtain ⟨j,e,h,he⟩ := extras v hv
    exact ⟨j,by simp [scope,h],he⟩
  have outside (p : P) : Fin.last n ∉ H.node p :=
    fun h => (D.exterior _).mpr rfl ((H.order _ _).mpr (D.under_root p) h)
  have avail : ∀ i, ∃ j, incidence S (F.arcs H) F.target i j = 1 := by
    rw [F.target_eq]
    exact H.available all F.parent prim _ outside extra
  let L : Multi.Lift S (F.arcs H) F.target (Cities n) H.Index := by
    rw [F.target_eq]
    exact H.lift D.connected all F.scope F.parent D.designated F.edge D.primaries
  have nn : 0 ≤ costs F c := label_nonnegative hc good
  have result := cover_spec hs H D.connected all F.scope F.parent D.designated F.edge D.primaries
    prim _ outside extra Fin.val_injective hu hd hr a (prices.symm ▸ nn)
  dsimp only at result
  rw [prices,←F.target_eq] at result
  obtain ⟨digits,best⟩ := result
  let q : Query := (diagramPlans D a u d r,xs)
  have hx : readCopies a (cover solve q) ∈ instanceSet S (F.arcs H) F.target := best.1
  obtain ⟨take,ht,first,mark⟩ := assigned hd hx
  obtain ⟨M,eq,hm,em⟩ := Buy.packets F.buy good off ht
  have book_eq : (expand q.1).1 = circuit a d F.target := by
    dsimp only [q,diagramPlans]
    rw [expand_plans H Fin.val_injective hu,F.target_eq]
    rfl
  refine ⟨hx,digits,take,M,first,?_,eq,⟨hm,em⟩,tree.spans M eq hm,?_⟩
  · change assignments (expand q.1).1 (cover solve q) = _
    rw [book_eq]
    exact mark
  obtain ⟨y,hy,_,paid⟩ := Multi.priced L D.connected all (cost:=costs F c) nn avail
    (cap:=budget - (2-3*p)*(∑ i, c (least i))) (by
      intro y hy lam
      obtain ⟨w,hw,meets,pr⟩ := offer y hy lam
      exact ⟨w,hw,meets,le_sub_iff_add_le.mpr pr⟩)
  have hmin : M.groups.minimum c = ∑ i, c (least i) := by
    change ∑ i, c (M.least i) = _
    rw [eq]
  change p*M.groups.physical c + (2-3*p)*M.groups.minimum c ≤ budget
  rw [hmin]
  exact le_sub_iff_add_le.mp ((M.physical_le digits).trans ((best.2 y hy).trans paid))

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.diagram_book
