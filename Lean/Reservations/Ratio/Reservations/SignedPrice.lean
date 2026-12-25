import Reservations.SignedPurchase
import Reservations.Thresholds

/-!
# Purchasing the physical graph at one retention threshold

The input is priced on the original cheapest edges and on tight laminar tests.
SignedPurchase converts each offer and its first price-vector estimate into a physical graph.
-/
noncomputable section
namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ}
inductive AtFirstPrice (c : Vec n) (tab : Retention.Table) (z base gap fix : ℝ) : Prop where
  | diagram {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))} {least : I → Edge n}
    (cheap : ∑ i, c (least i) ≤ 1-gap+(Column.rho:ℝ)*base-fix)
    (ok : D.Admissible) (lam : D.Nested)
    (size : Fintype.card I + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c least) (off : ∀ i, ¬(least i).IsDiag)
    (tree : Original F.buy least Set.univ) (bound : ∑ i, c (least i) ≤ mu)
    (supply : ∀ d, ∃ j e, F.buy j = .primary d e)
    (extras : ∀ u, u ≠ Fin.last n → ∃ j e, F.buy j = .extra e ∧ F.edge j = (u,Fin.last n))
    (offer : let A := incidence S (F.arcs H) F.target
             ∀ y ∈ TDI.packing A (costs F c), Laminar y → ∃ u : C → ℝ, 0 ≤ u ∧
               (∀ i, 0 < y i → demand S i ≤ (A *ᵥ u) i) ∧
               costs F c ⬝ᵥ u ≤ 2*(Column.p:ℝ)*(1-Retention.eta z/2)⁻¹ +
                 (Column.J:ℝ)*(2*base+tab.value z))
    (est : D.ProjAt c)

theorem AtFirstPrice.buy {c : Vec n} {tab : Retention.Table} {z base gap fix : ℝ}
    (hc : IsMetric c) (hz : z ∈ Set.Icc (0:ℝ) 1) (h : AtFirstPrice c tab z base gap fix) :
    Nonempty (SignedCoverInput c (Retention.term (Retention.net base gap fix tab.value) z)) := by
  obtain ⟨D,cheap,ok,lam,size,all,good,off,tree,bound,supply,extras,offer,est⟩ := h
  refine D.solveFirst hc ok lam size all good off tree bound supply extras ?_ est
  intro A y hy hl
  obtain ⟨u,nu,hu,price⟩ := offer y hy hl
  refine ⟨u,nu,hu,?_⟩
  have he : p = (Column.p:ℝ) := by norm_num [p,Column.p]
  have hb : (2-3*p) = (Column.b:ℝ) := by simp [Column.b,he]
  rw [hb,Retention.term_eq hz base gap fix (tab.value z) 0 0 0 0 0 tab.value (by ring)]
  apply Completion.assemble cheap
  simpa only [add_zero,sub_zero,mul_zero] using price

end Reservations.Purchase.Offer.Diagram
