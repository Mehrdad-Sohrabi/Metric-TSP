import Reservations.CommonLinks
import Reservations.DonorGraph
import Reservations.SignedPrice

/-! # Directed offers priced using the original link bundles -/
noncomputable section
namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ}
variable {c x : Vec n} {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}
inductive OnLinks (a : Grid.CommonLinks L K₀) (tab : Retention.Table) (z : ℝ) : Prop where
  | diagram {P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n (Fin a.count) P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype C] [Fintype P] 
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))} 
    (ok : D.Admissible) (lam : D.Nested)
    (size : a.count + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c a.least) (off : ∀ i, ¬(a.least i).IsDiag)
    (tree : Original F.buy a.least Set.univ)
    (supply : ∀ d, ∃ j e, F.buy j = .primary d e)
    (extras : ∀ u, u ≠ Fin.last n → ∃ j e, F.buy j = .extra e ∧ F.edge j = (u,Fin.last n))
    (offer : let A := incidence S (F.arcs H) F.target
             ∀ y ∈ TDI.packing A (costs F c), Laminar y → ∃ u : C → ℝ, 0 ≤ u ∧
               (∀ i, 0 < y i → demand S i ≤ (A *ᵥ u) i) ∧
               costs F c ⬝ᵥ u ≤ 2*(Column.p:ℝ)*(1-Retention.eta z/2)⁻¹ +
                 (Column.J:ℝ)*(2*a.ledger.F+tab.value z))
    (est : D.ProjAt c)

theorem OnLinks.priced {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
    (hc : IsMetric c) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀)
    (h : OnLinks a tab z) :
    AtFirstPrice c tab z a.ledger.F (Grid.mergeGap c x K₀ B.u) a.ledger.fix := by
  obtain ⟨D,ok,lam,size,all,good,off,tree,supply,extras,offer,est⟩ := h
  have hsize : Fintype.card (Fin a.count) + 1 = n := by simpa only [Fintype.card_fin] using size
  exact .diagram D (least := a.least) (a.ledger.common unit) ok lam hsize
    all good off tree (a.ledger.upper hc unit ht) supply extras offer est

/-- The panel funding of `DonorGraph` still supplies the signed input. -/
theorem PanelsAt.toProjAt {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} {D : Diagram F H}
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}
    (lam : D.Nested) (est : D.PanelsAt c) : D.ProjAt c :=
  FirstAt.toProjAt D lam (first_of_panels D est)

end Reservations.Purchase.Offer.Diagram
