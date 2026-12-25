import Reservations.PathStoppedPrice

/-!
# Section 6.4, the search and pair price comparison together

The remaining cost is the actual charge on the opening reservations
and the unedited search links, plus the join and subsequent edit terms.
The term A_f counts true stopped completions and the pair attachments.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Polygon.Problem
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n} {H : d.Region → Edges n}
  {chords : ∀ R, Labels (L.localPlan R).final.card} (P : PriceFamily L (L.quoted chords))
  (D : P.Directions) (A : PairRun L H)

def PairRun.Bound (W : Schedules.Realized L T) :=
  A.paid - (Column.B:ℝ)*A.count ≤
    μ*attachments L + pairAllowance L - ρ*Nsites L - payments W

theorem pair_bound (hc : IsMetric c) (W : Schedules.Realized L T) (H : d.Region → Edges n) :
    ∃ A : PairRun L H, A.Bound W := PairRun.construct W hc H

def terms (u : TourTerms) :=
  {u with bonus := P.bonus D A.earlier, fixed := P.fixedCount, trackedPairs := A.count}

def jointCost (g : Ledger) (u : TourTerms) :=
  P.paid + A.paid + lpCost c x / 2 + (Column.v:ℝ)*g.move -
    u.score - (Column.B:ℝ)*u.token - (Column.v:ℝ)*g.XP

theorem joint_upper (hc : IsMetric c) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (hd : P.admissible D)
    (W : Schedules.Realized L T) (ha : A.Bound W) (g : Ledger) (u : TourTerms) :
    P.jointCost A g u ≤ Paths.Global.upper L K W
      ((P.path D A.earlier).ledger (P.affected g))
      ((P.path D A.earlier).terms (P.terms D A u)) := by
  have h₁ := P.all_prices full D hd A.earlier
  have h₂ := P.price_budget hc unit ht
  unfold allowance paperStop ρ η TestBill.net at h₁
  rw [PairRun.Bound,Region.Schedule.mu_eq] at ha
  unfold ρ at ha
  simp only [Paths.Global.upper,Blocks.DirectionPlan.ledger,Blocks.DirectionPlan.terms,
    Blocks.ledgerFor,affected,terms,jointCost,fixedCount,bonus]
  linarith only [h₁,h₂,ha]

end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.joint_upper
