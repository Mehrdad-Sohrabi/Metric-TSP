import Reservations.PathSelectedEdits
import Reservations.PathMiddleDisjoint

/-!
# Section 6, actual payment and locations of the two edit allowances

The payments for tracked pair links cancel exactly in the original-unit
score. The only further movement and exchange costs used in this module
are their difference.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Residual
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {K T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} (a : Played P W)

def ledger (x : ℝ) : Ledger := ⟨0,0,0,0,0,0,x,0,a.editCost,0,0⟩

namespace Tracking
variable {a} (t : a.Tracking)

def booked : TourTerms := ⟨0,0,t.bypass,t.token,0,0,0,0⟩

def net (R) := (P.search R).paid - Charge c c x (a.reply.kit R (a.pairs.earlier R)) -
  cost (L.pairFee R) (t.keep R)

theorem net_total : (∑ R, t.net R) = a.reduction - (Column.B:ℝ)*t.token := by
  simp only [net,sum_sub_distrib,t.token_eq,payment,tracked,cost_add,sum_add_distrib,
    reduction,PriceFamily.paid,PairRun.paid,PairRun.charges,PairRun.finalCharges]
  ring

theorem net_score (m : ℝ) :
    a.score (a.ledger m) t.token = (∑ R, t.net R) + (Column.v:ℝ)*m := by
  rw [net_total,score,ledger]
  dsimp
  ring

end Tracking
end Reservations.Grid.PriceFamily.Played
