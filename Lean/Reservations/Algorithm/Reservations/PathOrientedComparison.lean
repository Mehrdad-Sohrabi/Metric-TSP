import Reservations.PathOrientedTree

/-!
# Proposition 6.1, remaining comparisons on the oriented path tree

All test and covering charges in this statement are evaluated from the
same assignment. The path-tour inputs are the triangle inequality,
token count and resulting tour estimate. The local inequality and the
edit bound remain separate.
-/
noncomputable section
namespace Reservations.Grid.Blocks.DirectionPlan
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic
set_option maxHeartbeats 3000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n} {B : Blocks L} (A : DirectionPlan B)

theorem comparisons (full : ∀ R, (L.localPlan R).Full) (C : ChildTrees d)
    (sub : ∀ R, (B.optimized R).lift ⊆ C.tree R)
    (hc : IsMetric c) (ht : IsKruskal (-c) K) (M : Finset (Fin (C.fullPrescription K).count))
    (W : Schedules.Realized L T) (r : Fin n) (g : Ledger) (u : TourTerms)
    (triangle : (Column.zeta:ℝ)*(A.bill.unblocked - A.bill.dPlus - g.edit) +
      (Column.B:ℝ)*u.bypass ≤ u.score + u.bonus +
        (Column.v:ℝ)*Paths.Global.middle (((C.fullPrescription K).withMid M).links L hc ht))
    (tokens : (Column.B:ℝ)*A.bill.blocked ≤
      (Column.B:ℝ)*u.token + (Column.B:ℝ)*(Nsites L-u.trackedPairs) +
        Bprime*(u.fixed - 2*Nsites L) + ((Column.B:ℝ)-Bprime)*L.sideContacts.total +
        (Column.B:ℝ)*u.bypass)
    (tour : TourAt c (upper L K W (A.ledger g) (A.terms u)))
    (localPrice : B.rankCharge + (1+Paths.Global.T)*A.bill.beyond + g.move +
      (Column.R:ℝ)*L.markSum + cs*g.affected ≤
        (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
        B.exchangeGain + g.XP + L.childE + wi*(L.HO + 2*rootCharge hc d r))
    (edits : τ*g.edit ≤ ordinaryPay L) :
    PaperComparisons hc (((C.fullPrescription K).withMid M).links L hc ht)
      W r (A.ledger g) (A.terms u) :=
  ⟨A.tree full C sub hc ht M,⟨rfl,triangle,tokens,tour⟩,localPrice,edits⟩

end Reservations.Grid.Blocks.DirectionPlan
#print axioms Reservations.Grid.Blocks.DirectionPlan.comparisons
