import Reservations.PathPlayedInputs

/-!
# Proposition 6.1 for a simultaneous reservation run

The paid tree and edited tree are compared in original units before
applying the scalar path elimination. The numerical hypotheses in
Played.Charges remain to be proved for suitable edits and assignments.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic
set_option maxHeartbeats 3000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card} {P : PriceFamily L (L.quoted chords)}
  (a : Played P W)

def price (K : Labels n) (g : Ledger) (u : TourTerms) :=
  upper L K W (a.plan.ledger (P.affected g)) (a.plan.terms (a.terms g u))

variable {a} {C : ChildTrees d} {hc : IsMetric c} {ht : IsKruskal (-c) K}
  {M : Finset (Fin (C.fullPrescription K).count)} {r : Fin n} {g : Ledger} {u : TourTerms}

theorem Charges.comparisons (h : a.Charges C hc ht M r g u) (hn : 3 ≤ n)
    (unit : lpCost c x = 1) (full : ∀ R, (L.localPlan R).Full) :
    PaperComparisons hc (((C.fullPrescription K).withMid M).links L hc ht)
      W r (a.plan.ledger (P.affected g)) (a.plan.terms (a.terms g u)) :=
  (h.inputs hn unit full).comparisons full

end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.Charges.comparisons
