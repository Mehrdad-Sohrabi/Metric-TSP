import Reservations.CloudDensityEnds

/-! # Mask all charges on strings outside the cycle support

The exchange still spans the entire heavy graph. The incidence
charges here are restricted to strings on retained cycles. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V : Piece n}
  {H T S : Labels q.final.card} {e : Label q.final.card}
  {C : q.CutPool J}
namespace RimSelection
variable (L : q.RimSelection J T)

def activeX (e : Label q.final.card) := if e ∈ (q.circuit J).pool then L.X e else 0
def activeM (e : Label q.final.card) := if e ∈ (q.circuit J).pool then L.M e else 0
def activeD (e : Label q.final.card) := if e ∈ (q.circuit J).pool then L.D e else 0
def activeMiddle (e : Label q.final.card) := if e ∈ (q.circuit J).pool then L.middle e else 0

theorem active_charges (hx : x ∈ subtourLP n) (hj : q.relevant J) :
    Paths.Density.Charges L.E L.activeD L.activeM L.activeX := by
  intro e he
  by_cases h : e ∈ (q.circuit J).pool
  · simpa only [activeD,activeX,activeM,ite_eq_left h] using L.charges hx hj e he
  simp [activeD,activeM,activeX,h]

theorem activeD_nn (hx : x ∈ subtourLP n) (hj : q.relevant J) (e) (he : e ∈ L.E) :
    0 ≤ L.activeD e := ite_nonneg (L.D_nn hx hj he) le_rfl

theorem activeM_nn (e) : 0 ≤ L.activeM e := ite_nonneg (L.M_nn e) le_rfl

theorem active_exchange (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) {p : Vec q.final.card}
    (b : Paths.Density.Base L.E (rank L.base) p) :
    ∃ F, Forest F (q.heavyPool J) ∧ L.base ∪ L.fixed ⊆ F ∧
      (∑ e ∈ L.E, (1-p e)*L.activeM e) ≤ ∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e := by
  have ok : L.base ∪ L.E ⊆ TSPGap.edgeFinset q.final.card := by
    rw [L.base_union]
    exact inter_subset_right.trans ((q.block_sub J).trans q.F_sub)
  have result := fractional_locked_paid ok L.base_disjoint
    (show L.fixed ⊆ L.E from inter_subset_left) (L.fixed_acyclic hj h t hk)
    L.activeM p (fun e _ => L.activeM_nn e) (fun e he => (b.range e he).1) b.rank_le b.full
  rwa [L.base_union] at result

theorem active_cost (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (hs : C.pool ⊆ L.base ∪ S) (he : S ⊆ L.E) (hc : C.pool ⊆ (q.circuit J).pool) :
    C.insideLoss + C.interiorFee ≤ (∑ e ∈ S, L.activeD e) + ∑ e ∈ L.E, L.activeMiddle e := by
  have sub : C.pool ⊆ L.base ∪ (S ∩ (q.circuit J).pool) := by
    intro e h
    exact mem_union.mpr ((mem_union.mp (hs h)).imp_right fun h' => mem_inter.mpr ⟨h',hc h⟩)
  have h := L.cost_bound hx hj sub (inter_subset_left.trans he)
  unfold activeD activeMiddle
  rw [sum_ite_mem,sum_ite_mem]
  refine h.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (inter_subset_inter he Subset.rfl) ?_))
  exact fun _ he' _ => L.middle_nn hx hj (mem_inter.mp he').1

end RimSelection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimSelection.active_cost
