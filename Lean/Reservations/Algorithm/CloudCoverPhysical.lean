import CloudCoverSlots
import CloudCoverDiagram

/-! Soundness of the actual records returned to the parity and
deletion routines, for every threshold diagram with the stated price
certificate. The address and occurrence number distinguish repeated
copies of a single edge. -/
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


variable {z : C → ℝ} {a : C ≃ Fin xs.length} {label : Edge n → ℕ}
  {take : Dir I ↪ Units z} {M : Packets c z take (costs F c)}

def issuedRow (a : C ≃ Fin xs.length) (label : Edge n → ℕ)
    (M : Packets c z take (costs F c)) (k : Units z) : Receipt :=
  (((a k.1).val,k.2.val),code label (M.emit (k,false)),code label (M.emit (k,true)))

theorem record_iff (h : F.Issued M) (b : Receipt) :
    b ∈ records F a label z M.main ↔ ∃ k : Units z, issuedRow a label M k = b := by
  constructor
  · intro hb
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ⟨⟨i,j,List.mem_range.mp hj⟩,by simp only [issuedRow,h.emit]⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    refine List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,?_⟩⟩
    simp only [issuedRow,h.emit]

theorem issued_inj : Function.Injective (issuedRow a label M) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ h
  have h₁ : (a i).val = (a u).val := congrArg (fun b : Receipt => b.1.1) h
  have h₂ : j.val = v.val := congrArg (fun b : Receipt => b.1.2) h
  have hi := a.injective (Fin.ext h₁)
  subst u
  rw [Fin.ext h₂]

theorem purchase_spec {solve : Solver} (hs : Exact solve)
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
    (hu : Function.Injective u) (hd : Function.Injective d) (hr : ∀ p, Function.Injective (r p))
    (label : Edge n → ℕ) :
    let out := purchase solve ((diagramPlans D a u d r,xs),tickets F a d label)
    ∃ x ∈ instanceSet S (F.arcs H) F.target, Digits x ∧
      ∃ (take : Dir I ↪ Units x) (M : Packets c x take (costs F c)),
        (∀ t, (take t).2.val = 0) ∧
        out.1 = (univ : Finset (Dir I)).toList.map (fun t => (d t+1,(a (take t).1).val)) ∧
        out.2 = records F a label x M.main ∧
        (∀ b, b ∈ out.2 ↔ ∃ k : Units x, issuedRow a label M k = b) ∧
        M.least = least ∧ F.Issued M ∧ Spans M.groups Set.univ ∧
        p*M.groups.physical c + (2-3*p)*M.groups.minimum c ≤ budget := by
  obtain ⟨hx,hb,pick,N,hfirst,hmark,hmin,issued,span,hprice⟩ :=
    diagram_book D hs hc all good off tree supply extras offer a prices hu hd hr
  have eq := paid_correct (z:=(book solve (diagramPlans D a u d r,xs)).1) hd label issued.main hmark
  refine ⟨_,hx,hb,pick,N,hfirst,hmark,eq,?_,hmin,issued,span,hprice⟩
  intro b
  exact (iff_of_eq (congrArg (fun S : List Receipt => b ∈ S) eq)).trans (record_iff issued b)

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.purchase_spec
