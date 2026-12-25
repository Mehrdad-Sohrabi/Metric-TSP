import Reservations.ScanQuote

/-!
# A finite nonempty set of entering columns at each wall
A directed extra from the new twin is always an option, and extra
choices include every eligible auxiliary. The cost of the selected
option is a separate part of the estimate.
-/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [Fintype C] [∀ q, DecidableEq (V q)]
   {S : ∀ q, Finset (Test (V q))} (A : PrimaryFlow F x c s) {z : ℝ}
   [Fintype P] (D : Diagram F H) (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))

def candidates (F : Offer n I P C) (H : Cells (Cities n) V) (r : Rows S) :=
  univ.filter fun j => incidence S (F.arcs H) F.target (.inl r) j = 1

include D ok A in
theorem possible (r : Rows S) : (candidates F H r).Nonempty := by
  obtain ⟨q,X⟩ := r
  obtain ⟨v,hv⟩ := ((ok q _).mp X.property).1.nonempty
  obtain ⟨h,hh⟩ := H.point (H.child q v)
  have mem : h ∈ H.expand X.val.inside := mem_biUnion.mpr ⟨v,hv,hh⟩
  have outside : Fin.last n ∉ H.node q :=
    fun h => (D.exterior _).mpr rfl ((H.order _ _).mpr (D.below q) h)
  have ne : h ≠ Fin.last n := fun he => outside (he ▸ H.expand_sub mem)
  have far : Fin.last n ∉ H.expand X.val.outside := fun ht => outside (H.expand_sub ht)
  obtain ⟨j,hs,he⟩ := A.extras h (Fin.last n) ne ne
  refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  change Test.coeff (F.arcs H q j) X.val = 1
  simp only [arcs,Cells.arcs,hs,Scope.counts,↓reduceIte,he]
  rw [H.local_coeff]
  simp [Test.coeff,mem,far]

def least (r : Rows S) :=
  (exists_min_image (candidates F H r) (Diagram.costs F c) (possible A D ok r)).choose

theorem cheapest (r : Rows S) :
    A.least D ok r ∈ candidates F H r ∧
    ∀ j ∈ candidates F H r, Diagram.costs F c (A.least D ok r) ≤ Diagram.costs F c j :=
  (exists_min_image (candidates F H r) (Diagram.costs F c) (possible A D ok r)).choose_spec

def choose (z : ℝ) (y : Rows S ⊕ Dir I → ℝ)
    (initial : C → ℝ) (nn : 0 ≤ initial) : A.Program H S z y where
  initial := initial
  nn := nn
  add r := {A.least D ok r}
  eligible := by
    intro r j hj
    rw [mem_singleton.mp hj]
    exact (mem_filter.mp (A.cheapest D ok r).1).2
  reserve := by
    intro q X _ _ _ _
    exact singleton_nonempty _

end Reservations.Purchase.Offer.PrimaryFlow
