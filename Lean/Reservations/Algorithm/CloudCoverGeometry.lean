import CloudCoverChoose

/-! In the two hierarchies of §7, all minimizers of the integer
tie-breaking objective have entries in {0,1,2} and attain the true
minimum of the primary, auxiliary and extra copy costs. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
variable {C : Type} [Fintype C] {m : ℕ} {r : C → ℕ} {c : C → ℤ}
  {x y z : C → ℝ}
open Cover Wall Multi
variable {U P D : Type} [PartialOrder P] [DecidableEq P] [DecidableEq U]
  [Fintype U] [Fintype P] [DecidableEq D] [Fintype D]
  {V : P → Type} [∀ p, DecidableEq (V p)] [∀ p, Fintype (V p)]
  {S : ∀ p, Finset (Test (V p))} {graph : ∀ p, V p → V p → Prop}

theorem hierarchy_optima (H : Hierarchy.Cells U V)
    (conn : ∀ p d e, Relation.ReflTransGen (graph p) d e)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (graph p))
    (sc : C → Scope D P) (parent : D → P) (design : ∀ d, V (parent d))
    (edge : C → U × U) (ok : H.Primaries sc parent design edge)
    (primary : ∀ d, ∃ j, sc j = .primary d)
    (twin : U) (outside : ∀ p, twin ∉ H.node p)
    (extras : ∀ u, u ≠ twin → ∃ j, sc j = .extra ∧ edge j = (u,twin)) :
    BoundedOptima (TDI.cover
      (Multi.incidence S (H.arcs sc parent edge) (fun j => (sc j).direction)) (Multi.demand S)) := by
  intro w hw
  obtain ⟨x,_,h,_,hbox,_⟩ :=
    H.geometric_cover conn allTests sc parent design edge ok primary twin outside extras hw
  exact ⟨x,h,hbox⟩

theorem hierarchy_decode (H : Hierarchy.Cells U V)
    (conn : ∀ p d e, Relation.ReflTransGen (graph p) d e)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (graph p))
    (sc : C → Scope D P) (parent : D → P) (design : ∀ d, V (parent d))
    (edge : C → U × U) (ok : H.Primaries sc parent design edge)
    (primary : ∀ d, ∃ j, sc j = .primary d)
    (twin : U) (outside : ∀ p, twin ∉ H.node p)
    (extras : ∀ u, u ≠ twin → ∃ j, sc j = .extra ∧ edge j = (u,twin))
    (inj : Function.Injective r) (range : ∀ i, r i < m) (hc : 0 ≤ c) :
    let K := TDI.cover (Multi.incidence S (H.arcs sc parent edge)
      (fun j => (sc j).direction)) (Multi.demand S)
    TDI.minimizes K (decode (radix m r c)) z → Digits z ∧ TDI.minimizes K (decode c) z :=
  decode_optimum (hierarchy_optima H conn allTests sc parent design edge ok primary twin outside extras)
    inj range hc

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.hierarchy_decode
