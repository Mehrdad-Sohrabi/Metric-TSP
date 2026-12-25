import Reservations.PathRegionalPremium
/-!
# Exact unused premium on each block in Section 6
The omitted heavy edges are partitioned by blocks. Keeping each
difference gives an identity before summing over the hierarchy.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Residual
open Paths.Polygon.Problem Paths.Search
set_option maxHeartbeats 2600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {T : Labels q.final.card} {J : Finset (Piece n)}

variable {q} {B : q.BlockTrees}
namespace RegionalDirections
variable (A : RegionalDirections B T) (G : Edges n)
  (Q : Book q.F q.U) (l : Label q.final.card → Label n)

def premiumGap (J : Finset (Piece n)) :=
  ρ * ((A.blockBill G J).net + q.blockLosses J + q.hardLoss J + q.overcharge J) +
    (∑ e ∈ q.heavyPool J \ B.heavy J, Q.available x e) -
    ((∑ e ∈ B.heavy J, Q.correction x e (l e)) + A.priorAt G Q l J)

theorem premiumGap_nonneg (hx : x ∈ subtourLP n) (hq : q.Full) (hf : A.funded Q)
    (hj : J ∈ q.blocks.blocks) : 0 ≤ A.premiumGap G Q l J :=
  sub_nonneg.mpr (A.each_premium G Q l hx hq hf hj)

theorem regional_gap :
    (∑ e ∈ B.fixed, Q.correction x e (l e)) + A.preSaving G Q l +
      (∑ J ∈ q.blocks.blocks, A.premiumGap G Q l J) =
      ρ * ((A.regionBill G).net + q.QO + q.QC + ∑ U ∈ q.final, q.heavyInc U) +
      ∑ e ∈ q.heavyEdges \ B.fixed, Q.available x e := by
  unfold premiumGap preSaving
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,q.loss_total,q.hard_total,
    q.extra_total,B.unfixed_sum]
  rw [BlockTrees.fixed,sum_biUnion B.fixed_disjoint,regionBill,TestBill.net_total]
  ring

end RegionalDirections
end Reservations.Bands.Region.Schedule
