import CloudCoverFrame
import CloudCoverAnswer

/-! Bundling all local transportation frames and the primary demands. -/
namespace Reservations.Paper.DirectedLP
open SmallCut
abbrev Input := ℕ × Sketch × List ℚ

def run (solve : Solver) (p : Input) := answer solve p.1 (build p.2.1) p.2.2

noncomputable section
open Finset Matrix Classical Cover Multi
set_option maxHeartbeats 2100000
set_option maxRecDepth 8000
variable {P D C : Type} {V : P → Type} [Fintype P] [Fintype C] [Fintype D]
  [DecidableEq D] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
  {S : ∀ p, Finset (Test (V p))} {adj : ∀ p, V p → V p → Prop}
  {arcs : LocalArcs V C} {target : C → Option D}
  {n : ℕ} {e : Coord V C ≃ Fin n} {xs : List ℚ} {r : ∀ p, V p → ℕ} {d : D → ℕ}

def sketch (e : Coord V C ≃ Fin n) (d : D → ℕ) (r : ∀ p, V p → ℕ)
    (adj : ∀ p, V p → V p → Prop) (arcs : LocalArcs V C) (target : C → Option D) : Sketch :=
  (circuit (copyAddr e) d target,
   (univ : Finset P).toList.flatMap fun p =>
    (univ : Finset (Option (V p))).toList.flatMap fun w =>
      (univ : Finset (V p)).toList.map fun t =>
        board (r p) (adj p) (arcs p) (copyAddr e) w t (pipeAddr e p w t))

theorem build_sketch (hd : Function.Injective d) (hr : ∀ p, Function.Injective (r p))
    (e : Coord V C ≃ Fin n) (adj : ∀ p, V p → V p → Prop)
    (arcs : LocalArcs V C) (target : C → Option D) :
    build (sketch e d r adj arcs target) = blockRows e adj arcs target := by
  simp only [sketch,build,blockRows,initial_circuit (copyAddr e) hd,
    List.flatMap_assoc,List.flatMap_map,named_frame _ _ _ _ _ _ (hr _)]

theorem run_spec {solve : Solver} (hs : Exact solve)
    (hd : Function.Injective d) (hr : ∀ p, Function.Injective (r p))
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    (opt : BoundedOptima (instanceSet S arcs target))
    (h : Front e xs) (nn : 0 ≤ original e xs) :
    let z := run solve (n,sketch e d r adj arcs target,xs)
    let x := original e z
    Digits x ∧ TDI.minimizes (instanceSet S arcs target) (original e xs) x := by
  simp only [run,build_sketch hd hr]
  exact answer_correct hs allTests opt h nn

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.run_spec
