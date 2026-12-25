import Reservations.PathExactBudget

/-!
# Section 6.4, the path comparison before edits and pair adjustments

This is the common scale for simultaneous reservation credits. All
prices, counts and savings below are functions of the constructed
searches and the assignment. In particular the selected-chord count
has not yet been relaxed to Q_s.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Polygon.Problem Schedules
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n}
  {chords : ∀ R, Labels (L.localPlan R).final.card} (P : PriceFamily L (L.quoted chords))
  (D : P.Directions) (G : d.Region → Edges n)

def original := P.paid + (1+paperStop)*attachments L + pairAllowance L + lpCost c x / 2
def bonus := P.chordSaving + P.previous D G

theorem original_cost (hc : IsMetric c) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (hp : ∀ R, (P.search R).Bound) (hd : P.admissible D) :
    P.original + P.bonus D G ≤
      ideal L K + paperStop*(2*Nsites L + (L.missing/2-L.bridgeCredit)) +
      (η*ρ)*P.selected +
      ρ*(L.bridgeCredit + (P.path D G).bill.net + (L.QO+L.QC) + L.HO) := by
  have h := P.priced hp D hd G
  unfold allowance at h
  unfold original bonus
  linarith only [h,P.price_budget hc unit ht]

def affected (g : Ledger) := {g with affected := P.selected}
def rewarded (u : TourTerms) := {u with bonus := P.bonus D G}

def afterEdits (W : Schedules.Realized L T) (g : Ledger) (u : TourTerms) :=
  P.original - Bprime*u.fixed + (Column.v:ℝ)*g.move - ρ*Nsites L - u.score -
    (Column.B:ℝ)*u.token - (Column.v:ℝ)*g.XP + (Column.B:ℝ)*u.trackedPairs - payments W

theorem edited_upper (hc : IsMetric c) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (hp : ∀ R, (P.search R).Bound) (hd : P.admissible D)
    (W : Schedules.Realized L T) (g : Ledger) (u : TourTerms)
    (tour : TourAt c (P.afterEdits W g u)) :
    TourAt c (upper L K W ((P.path D G).ledger (P.affected g))
      ((P.path D G).terms (P.rewarded D G u))) := by
  obtain ⟨v,w,hw,hcost⟩ := tour
  refine ⟨v,w,hw,hcost.trans ?_⟩
  have h := P.original_cost D G hc unit ht hp hd
  unfold paperStop ρ η TestBill.net at h
  simp only [Paths.Global.upper,Blocks.DirectionPlan.ledger,Blocks.DirectionPlan.terms,Blocks.ledgerFor,
    affected,rewarded,afterEdits,ρ]
  linarith only [h]

end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.edited_upper
