import Reservations.Coalesce
import Reservations.Branching
import Reservations.SignedPurchase
import Reservations.Means

/-!
# The donor conditions for a geometric occurrence system

These proofs specialize the child obstruction to the purchased graph.
Regularity of the ordered system, a condition of the short-cut and donor
calculations, follows from the physical construction. The open estimate
concerns local panels and their mean payments only.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 800000

variable {I J V : Type} [Fintype I] [Fintype J]
    {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx)

def Order.ChildLaw (o : CycleTree.Order B s idx) : Prop :=
  ∀ (j : Owners B s) (b : Bool) (u v : J → F), o.Branching j b u v →
    (o.system.representations (o.system.mark j)).card ≤ 1 ∧
    ∀ (C : Finset (J → F)), (∀ x ∈ C, o.system.Below (o.system.ht j) x) →
      (∀ x ∈ C, o.Admitted (o.system.ht j) x) → u ∈ C → v ∈ C → ¬ Circuit C

theorem Order.childLaw (hg : Represents (labels B.tree B.chord) o.system.raw univ)
    (hh : o.system.Distinct) : o.ChildLaw := by
  intro j b u v h
  exact ⟨h.one_representation hg hh,h.no_circuit hg hh⟩

namespace Physical
variable {n : ℕ} {K E : Type} {G : Groups n I K} (A : Physical G E)
    [Fintype E] {f : Sides (I := I) (n := n)} {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

theorem regular (span : Spans G Set.univ) (cut : A.Elementary f) :
    o.system.Regular := by
  refine ⟨o.coordinates,?_,?_⟩
  · intro j i eq
    exact j.property.2 i (eq.symm.trans (o.mark j))
  · intro j i ht
    obtain ⟨b,hb⟩ := A.marked_top o span cut ht
    exact ⟨b,congrArg o.system.raw hb⟩

theorem actual (span : Spans G Set.univ) (cut : A.Elementary f) :
    Represents (labels A.basis.tree A.basis.chord) o.system.raw univ := by
  apply represents
  convert A.system_cographic o span cut using 1

theorem childLaw (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) : o.ChildLaw :=
  o.childLaw (A.actual o span cut) (A.system_distinct o del cut)

def Panels (A : Physical G E) {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx) : Prop :=
  o.system.Regular → o.system.Distinct → o.ChildLaw →
  Represents (labels A.basis.tree A.basis.chord) o.system.raw univ → o.system.SingleDonors

theorem first_of_panels (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) (panels : A.Panels o) : A.First o := by
  have reg := A.regular o span cut
  have hh := A.system_distinct o del cut
  exact o.system.first_of_single_donors hh reg
    (panels reg hh (A.childLaw o span cut del) (A.actual o span cut))

end Physical
end Reservations.Cover.CycleTree

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 800000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [DecidableEq I]
    [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}

/-- It suffices to fund each owner locally on the actual systems constructed
from feasible directed purchases. -/
def PanelsAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M)
    (s : Physical.Sides (I := I) (n := n))
    (o : CycleTree.Order (m.physical r).basis s (D.index m r)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s → A.Panels o

theorem first_of_panels (panels : D.PanelsAt c) : D.FirstAt c := by
  intro x take M m r s o A feasible bound span size del cut
  exact A.first_of_panels o span cut del
    (panels M m r s o feasible bound span size del cut)

end Reservations.Purchase.Offer.Diagram
#print axioms Reservations.Purchase.Offer.Diagram.first_of_panels
