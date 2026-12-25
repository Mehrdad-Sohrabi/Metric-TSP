import Reservations.ManuscriptSelection
import Reservations.SignedPurchase

/-!
# Section 13 applied to the purchased diagrams of Section 8

For each ordered system that the diagram may issue it suffices to give
the descending pass, the donor adjustments, the panel estimates and the
cut inequalities for those adjustments. No lower bound on a signed
optimum or tour appears in this hypothesis.
-/
noncomputable section
namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Selection.System
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

def HasSelective : Prop :=
  o.system.SelectionData

theorem signed_of_selective (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) (h : A.HasSelective o) : A.SignedOK f := by
  obtain ⟨Ω,inst,scan,shape,Z,N,⟨panels⟩,single⟩ :=
    SelectionData.trials o.system h (A.system_distinct o del cut) (A.regular o span cut)
      (o.child_restriction (A.childLaw o span cut del))
  exact A.signed_of_selective_cases o span cut del scan shape panels
    (scan.of_counts (A.system_distinct o del cut) (A.regular o span cut) shape single)

end Reservations.Cover.CycleTree.Physical

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}

def SelectiveAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M) (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s →
    ∀ o : CycleTree.Order A.basis s (D.index m r),
      A.HasSelective o

omit [Fintype P] [(p : P) → Fintype (V p)] in
theorem projAt_of_selective (lam : D.Nested) (h : D.SelectiveAt c) : D.ProjAt c := by
  intro x take M m r s A feasible bound span size del cut
  let o := D.ordered m r lam span cut
  exact A.signed_of_selective o span cut del (h M m r s feasible bound span size del cut o)

end Reservations.Purchase.Offer.Diagram
#print axioms Reservations.Purchase.Offer.Diagram.projAt_of_selective
