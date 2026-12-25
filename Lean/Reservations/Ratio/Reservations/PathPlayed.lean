import Reservations.PathReplyBase

/-!
# Section 6.3, realized costs of a simultaneous reservation run

The tour inequality uses the actual charge difference of the reply.
The score, bypass payment, relocation cost and saved prescription
premiums still need the manuscript's joint lower bound. Separating
that numerical comparison keeps the tour construction unconditional.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Route
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n}
  {chords : ∀ R, Labels (L.localPlan R).final.card} (P : PriceFamily L (L.quoted chords))
  (W : Schedules.Realized L T)

structure Played where
  prior : d.Region → Edges n
  pairs : PairRun L prior
  reply : Reply L
  dirs : P.Directions
  closed : pairs.Complete reply
  bound : pairs.Bound W
  funded : P.admissible dirs

theorem play (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full) (F : Reply L) :
    ∃ a : Played P W, a.reply = F := by
  obtain ⟨H,A,ha,hc⟩ := PairRun.generate F hc W
  obtain ⟨D,hd⟩ := P.exists_assignment full
  exact ⟨⟨H,A,F,D,hc,ha,hd⟩,rfl⟩

theorem plays (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full) :
    Nonempty (Played P W) :=
  ⟨(P.play W hc full P.baseReply).choose⟩

namespace Played
variable {P W} (a : Played P W)

def plan := P.path a.dirs a.pairs.earlier

def reduction := P.paid + a.pairs.paid - (a.pairs.charges + a.pairs.finalCharges a.reply)

def score (g : Ledger) (token : ℝ) :=
  a.reduction + (Column.v:ℝ)*g.move - (Column.B:ℝ)*token - (Column.v:ℝ)*g.XP

def earned (g : Ledger) (u : TourTerms) := {u with score := a.score g u.token}

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (g : Ledger) (u : TourTerms) :
    TourAt c (P.jointCost a.pairs g (a.earned g u)) := by
  have h := a.pairs.tour a.reply a.closed hn hc
  convert h using 1
  simp only [jointCost,earned,score,reduction]
  ring

theorem no_edit (h : a.reply = P.baseReply) : 0 ≤ a.reduction := by
  rw [reduction,h]
  linarith only [a.pairs.paid_ge,P.base_paid a.pairs]

end Played
end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.Played.tour
