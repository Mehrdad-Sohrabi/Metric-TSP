import Reservations.PathAdvanceWitness
import Reservations.PathPaperPrice

/-!
# Exact elimination of the auxiliary variables of Proposition 6.1

The criterion keeps the actual path, middle-edge and root quantities.
It has no variables for the choice of directions or intermediate
allocation of the path price.
-/
noncomputable section
namespace Reservations.Paths.Global
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules Grid
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {tree K : Labels n} {hc : IsMetric c} {r : Fin n}
  {links : CommonLinks L K} {W : Realized L tree} {g : Ledger} {u : TourTerms}

def pathRoom (hc : IsMetric c) (L : D.Schedules hx) (r : Fin n) :=
  (R:ℝ)*(L.termRank-L.markSum)+qE*L.QC + L.articulationDraw + L.extra +
    L.childE + wi*(L.HO + 2*rootCharge hc D r)

def maximumPrice (hc : IsMetric c) (links : CommonLinks L K) (W : Realized L tree) (r : Fin n) :=
  witnessPrice (pathRoom hc L r) L.sideContacts K W (requiredRank links) ((v:ℝ)*middle links)

theorem PaperComparisons.le_maximum (h : PaperComparisons hc links W r g u) :
    upper L K W g u ≤ maximumPrice hc links W r := by
  refine witness_maximum h.tour ?_ ?_ h.edits
  · unfold requiredRank
    linarith only [h.tree]
  unfold pathRoom
  linarith only [h.localPrice]

theorem paperComparisons_of_price {required mid : ℝ}
    (hr : requiredRank links ≤ required)
    (hm : mid ≤ (v:ℝ)*middle links)
    (tour : TourAt c (witnessPrice (pathRoom hc L r) L.sideContacts K W required mid)) :
    ∃ g u, PaperComparisons hc links W r g u := by
  refine ⟨_,_,?_,witness_tour _ _ tour hm,?_,?_⟩
  · simp only [witnessLedger]
    unfold requiredRank at hr
    linarith only [hr]
  · simp only [witnessLedger,pathRoom]
    exact le_of_eq (by ring)
  exact (editLimit_eq L).le

theorem paperComparisons_iff :
    (∃ g u, PaperComparisons hc links W r g u) ↔ TourAt c (maximumPrice hc links W r) := by
  constructor
  · rintro ⟨g,u,h⟩
    obtain ⟨v,w,hw,hcost⟩ := h.tour.tour
    exact ⟨v,w,hw,hcost.trans h.le_maximum⟩
  exact paperComparisons_of_price le_rfl le_rfl

end Reservations.Paths.Global
#print axioms Reservations.Paths.Global.paperComparisons_iff
