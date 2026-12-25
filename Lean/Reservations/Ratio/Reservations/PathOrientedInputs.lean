import Reservations.PathOrientedComparison

/-!
# Remaining inputs of Section 6 for the manuscript pricing inequality

The assignment already fixes W, U, D^+, X_F, the rank term, the
unblocked test total and the count of blocked witnesses. Only the
other terms of the two records are read from the input.
-/
noncomputable section
namespace Reservations.Grid.Blocks.DirectionPlan
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic
set_option maxHeartbeats 2800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n} {B : Blocks L} (A : DirectionPlan B)

structure Inputs (C : ChildTrees d) (hc : IsMetric c) (ht : IsKruskal (-c) K)
    (M : Finset (Fin (C.fullPrescription K).count)) (W : Schedules.Realized L T)
    (r : Fin n) (g : Ledger) (u : TourTerms) : Prop where
  attachments : ∀ R, (B.optimized R).lift ⊆ C.tree R
  triangle : (Column.zeta:ℝ)*(A.bill.unblocked - A.bill.dPlus - g.edit) +
    (Column.B:ℝ)*u.bypass ≤ u.score + u.bonus +
      (Column.v:ℝ)*Paths.Global.middle (((C.fullPrescription K).withMid M).links L hc ht)
  tokens : (Column.B:ℝ)*A.bill.blocked ≤
    (Column.B:ℝ)*u.token + (Column.B:ℝ)*(Nsites L-u.trackedPairs) +
      Bprime*(u.fixed - 2*Nsites L) + ((Column.B:ℝ)-Bprime)*L.sideContacts.total +
      (Column.B:ℝ)*u.bypass
  tour : TourAt c (upper L K W (A.ledger g) (A.terms u))
  localPrice : B.rankCharge + (1+Paths.Global.T)*A.bill.beyond + g.move +
    (Column.R:ℝ)*L.markSum + cs*g.affected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      B.exchangeGain + g.XP + L.childE + wi*(L.HO + 2*rootCharge hc d r)
  edits : τ*g.edit ≤ ordinaryPay L

variable {A} {C : ChildTrees d} {hc : IsMetric c} {ht : IsKruskal (-c) K}
  {M : Finset (Fin (C.fullPrescription K).count)} {W : Schedules.Realized L T}
  {r : Fin n} {g : Ledger} {u : TourTerms}

theorem Inputs.comparisons (ai : A.Inputs C hc ht M W r g u)
    (full : ∀ R, (L.localPlan R).Full) :
    PaperComparisons hc (((C.fullPrescription K).withMid M).links L hc ht)
      W r (A.ledger g) (A.terms u) :=
  A.comparisons full C ai.attachments hc ht M W r g u ai.triangle ai.tokens ai.tour ai.localPrice ai.edits

end Reservations.Grid.Blocks.DirectionPlan
#print axioms Reservations.Grid.Blocks.DirectionPlan.Inputs.comparisons
