import CloudCoverLayout
import CloudCoverRoute

/-! The optimization result for arbitrary valid orderings of
the raw geometric input. -/
namespace Reservations.Paper.DirectedLP
open Matrix Classical Cover Multi Wall SmallCut
set_option maxHeartbeats 1900000
set_option maxRecDepth 8200
variable {U P D C : Type} [PartialOrder P] [DecidableEq P] [DecidableEq U]
  [Fintype U] [Fintype P] [DecidableEq D] [Fintype D] [Fintype C]
  {V : P → Type} [∀ p, DecidableEq (V p)] [∀ p, Fintype (V p)]
  {S : ∀ p, Finset (Test (V p))} {graph : ∀ p, V p → V p → Prop}
  {xs : List ℚ}

theorem ReadPlans.optimal {solve : Solver} (hs : Exact solve) (H : Hierarchy.Cells U V)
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
    (ord : C ≃ Fin xs.length) (nn : 0 ≤ readCopies ord xs) {q : Plans}
    (h : ReadPlans H ord idU idP idD idV graph sc parent edge q) :
    let z := readCopies ord (cover solve (q,xs))
    Digits z ∧ TDI.minimizes (instanceSet S (H.arcs sc parent edge) (fun i => (sc i).direction))
      (readCopies ord xs) z :=
  schedule_spec hs hu hd hr allTests
    (hierarchy_optima H conn allTests sc parent design edge ok primary twin outside extras)
    xs ord nn (h.compiled hv hu)

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.ReadPlans.optimal
