import Reservations.LostVolume
/-! # Restoration conditions on the original links, without a fractional optimum hypothesis -/
noncomputable section
namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ}
variable {c x : Vec n} {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}
inductive OnFlows (a : Grid.CommonLinks L K₀) (tab : Retention.Table) (z : ℝ) : Prop where
  | diagram {P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n (Fin a.count) P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype C] [Fintype P] 
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))} 
    (ok : D.Admissible) (lam : D.Nested)
    (size : a.count + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c a.least) (off : ∀ i, ¬(a.least i).IsDiag)
    (tree : Original F.buy a.least Set.univ)
    (pool : PrimaryFlow F x c a.s)
    (pay : let M := incidence S (F.arcs H) F.target
             ∀ y ∈ TDI.packing M (costs F c), Laminar y →
               ∃ R : pool.Restore H S z y, R.balance a.ledger.m ≤ (Column.J:ℝ)*tab.value z)
    (est : D.ProjAt c)

theorem OnFlows.toLinks {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
    (hc : IsMetric c) (unit : lpCost c x = 1) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (h : OnFlows a tab z) : OnLinks a tab z := by
  obtain ⟨D,ok,lam,size,all,good,off,tree,pool,pay,est⟩ := h
  refine .diagram D ok lam size all good off tree pool.supply pool.outbound ?_ est
  refine PrimaryFlow.offer D (A := pool) hc hx unit hz good all ?_
  intro y hy la
  obtain ⟨R,hR⟩ := pay y hy la
  exact ⟨R,R.fixed hR⟩

end Reservations.Purchase.Offer.Diagram
