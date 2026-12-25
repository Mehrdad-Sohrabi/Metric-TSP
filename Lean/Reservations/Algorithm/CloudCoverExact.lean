import CloudCoverRoute
import CloudSideSolve

/-! An exact polynomial-time directed-cover optimizer for the two
§7 hierarchies. The LP answer includes the transportation coordinates.
Reading its initial block recovers a minimum-cost integral cover. -/
namespace Reservations.Paper.DirectedLP
open Matrix Classical Cover Multi Wall SmallCut
open Cslib.Complexity PaperLib.Optimization.EllipsoidLP
open Turing Turing.MultiTapeTM
set_option maxHeartbeats 2100000
set_option maxRecDepth 8200

def optimize (p : Query) := DirectedLP.cover solve p

theorem solve_exact : Exact solve := by
  rintro n rows cost ⟨v,hv⟩
  let C := rows.map asRow
  let F : Set (Fin n → ℝ) := {u |
    (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ u ≤
      fun i => (LPFeasibility.rhs C i : ℝ)}
  have hf : ∃ u, u ∈ F := ⟨v,(matrix_iff rows v).mpr hv.1⟩
  have hb : BddBelow ((fun u => evaluate u cost) '' F) := by
    refine ⟨evaluate v cost,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hv.2 _ ((matrix_iff rows u).mp hu)
  obtain ⟨z,hz,_,legal,optimal⟩ := lpMinimize_spec n C cost hf hb
  change TDI.minimizes (feasible n rows) (objective cost)
    (atIndex ((lpMinimize n C cost).getD []))
  rw [hz]
  refine ⟨(matrix_iff rows _).mp (matrix_cast C z legal),?_⟩
  exact fun y hy => optimal y ((matrix_iff rows y).mpr hy)

variable {U P D C : Type} [PartialOrder P] [DecidableEq P] [DecidableEq U]
  [Fintype U] [Fintype P] [DecidableEq D] [Fintype D] [Fintype C]
  {V : P → Type} [∀ p, DecidableEq (V p)] [∀ p, Fintype (V p)]
  {S : ∀ p, Finset (Test (V p))} {graph : ∀ p, V p → V p → Prop}
  {xs : List ℚ}

theorem optimize_spec (H : Hierarchy.Cells U V)
    (conn : ∀ p d z, Relation.ReflTransGen (graph p) d z)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (graph p))
    (sc : C → Scope D P) (parent : D → P) (design : ∀ d, V (parent d))
    (edge : C → U × U) (ok : H.Primaries sc parent design edge)
    (primary : ∀ d, ∃ j, sc j = .primary d)
    (twin : U) (outside : ∀ p, twin ∉ H.node p)
    (extras : ∀ u, u ≠ twin → ∃ j, sc j = .extra ∧ edge j = (u,twin))
    {idU : U → ℕ} {idP : P → ℕ} {idD : D → ℕ} {idV : ∀ p, V p → ℕ}
    (hv : Function.Injective idU) (hu : Function.Injective idP)
    (hd : Function.Injective idD) (hr : ∀ p, Function.Injective (idV p))
    (ord : C ≃ Fin xs.length) (nn : 0 ≤ readCopies ord xs) :
    let a := H.arcs sc parent edge
    let t := fun j => (sc j).direction
    let z := readCopies ord (optimize (plans H ord idU idP idD idV graph sc parent edge,xs))
    Digits z ∧ TDI.minimizes (instanceSet S a t) (readCopies ord xs) z :=
  cover_spec solve_exact H conn allTests sc parent design edge ok primary twin outside extras
    hv hu hd hr ord nn

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.optimize_spec
#print axioms Reservations.Paper.DirectedLP.solve_exact
