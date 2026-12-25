import Reservations.CloudDensityActive
import Reservations.CloudDensityContain

/-! # A single cut and one trial-preserving forest exchange

This is the large-rank comparison of §6.7. All terms on the right
are attached to the original schedule. The forest is only changed
on representative rim edges, and retains every prescribed test. -/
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

open Paths.Density Paths.Price Column

theorem pressure_bound (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (ha : (edgeGraph L.base).IsAcyclic) (he : S ⊆ L.E) :
    ∃ C : q.CutPool J,
      pressure (rank L.base) L.activeD S ≤ C.benefit + q.overcharge J +
        ∑ e ∈ L.E, L.activeMiddle e := by
  obtain ⟨C,hc,hp⟩ := L.selected_pool hj ha he
  have cost := L.active_cost hx hj hc he (C.included hj)
  refine ⟨C,?_⟩
  rw [pressure,CutPool.benefit]
  linarith only [hp,cost]

theorem density_payment (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (hl : Large L.base L.E) :
    ∃ (C : q.CutPool J) (F : Labels q.final.card), Forest F (q.heavyPool J) ∧ L.base ∪ L.fixed ⊆ F ∧
      2*(f:ℝ)*q.cycles J ≤ (ae:ℝ)*(rank L.base L.E-1) +
        (w₀:ℝ)*(C.benefit + q.overcharge J) +
        (qE:ℝ)*(∑ e ∈ L.E, L.activeX e) +
        (w₀:ℝ)*(∑ e ∈ L.E, L.activeMiddle e) +
        ∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e := by
  have ha := L.base_acyclic hj h t hk
  have ok : L.base ∪ L.E ⊆ TSPGap.edgeFinset q.final.card := by
    rw [L.base_union]
    exact inter_subset_right.trans ((q.block_sub J).trans q.F_sub)
  obtain ⟨S,hs,_,p,b,cost⟩ := fractional_cover ok L.base_disjoint hl
    (L.active_charges hx hj) (L.activeD_nn hx hj)
  obtain ⟨C,hC⟩ := L.pressure_bound hx hj ha hs
  obtain ⟨F,hF,hk',paid⟩ := L.active_exchange hj h t hk b
  refine ⟨C,F,hF,hk',?_⟩
  rw [L.pool_eq hj ha] at cost
  linarith only [cost,paid,mul_le_mul_of_nonneg_left hC weight_limits.1]

end RimSelection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimSelection.density_payment
