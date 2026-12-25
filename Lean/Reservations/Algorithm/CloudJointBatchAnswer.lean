import CloudJointBatchTour
import CloudJointBilled
import CloudJointSurveyPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact price bounds on the output of each adaptive batch -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore.Quoted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle Paper.Cable
set_option maxHeartbeats 1650000
set_option maxRecDepth 10200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {S : Finset (Fin L.m)} {pay : Fin L.m → ℝ}
  (H : Quoted W pay S) (full : ∀ R, (L.localPlan R).Full)
  (hT : Bands.Greedy L.priorityKey T) {code : ℤ ↪ ℕ}
  {q : Reservations.Prices (n+1)} (hc : IsMetric c) (hn : 2 ≤ n)
  (unit : lpCost c x = 1) (hq : Reservations.Metric q) (eq : realCost q = c)
  {book : Receipt.Stock} (stock : H.batch.StockAt full book)
include hT hc hn unit hq eq stock

theorem bridge_tour (miss : ∀ i ∈ S, ¬Stayed L i) {b : Board.Board}
    (ok : (H.bridges full hT miss).BoardSpec code b) :
    ∃ ht : MetricTSP.IsTour (n+1) (Receipt.bridge (input q,b,book)),
      cycleCost q ht ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) := by
  let N := H.bridges full hT miss
  let a := Paper.Cable.read H.batch.sites.card (Board.run b).1
  obtain ⟨paid,dec,cap⟩ := H.bridge_rows full hT miss hc hn unit ok
  have raw := N.agenda_valid (fun _ => rfl) (fun _ _ => rfl) ok (Board.run b).1
  let rows := Receipt.issue (book,Board.agenda b (Board.run b).1,Board.run b)
  obtain ⟨ht,bound⟩ := N.replay_run (es:=Board.paying b) (rows:=rows) hT hn hq eq unit
    a dec ⟨paid,N.billed hT raw stock⟩
  exact ⟨ht,bound.trans cap⟩

theorem spine_tour (cuts : PathCuts L T S) (F : Finset (Fin L.m))
    (own : ∀ i ∈ S, PrimaryOwn L F i) (stay : ∀ i ∈ S, Stayed L i)
    {b : PathBoard.Plan} (ok : H.PlanSpec full F code b) :
    ∃ ht : MetricTSP.IsTour (n+1) (Receipt.spine (input q,b,book)),
      cycleCost q ht ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) := by
  let N := H.splitTrees full hT cuts F own
  let a := Paper.Cable.read H.batch.sites.card (PathBoard.run b).1
  obtain ⟨paid,dec,cap⟩ := H.spine_rows full hT cuts F own stay hc hn unit ok
  have raw := H.dispatch_valid full hT cuts F own ok (PathBoard.run b).1
  let rows := Receipt.issue (book,PathBoard.dispatch b (PathBoard.run b).1,PathBoard.run b)
  obtain ⟨ht,bound⟩ := N.replay_run (es:=PathBoard.paying b) (rows:=rows) hT hn hq eq unit
    a dec ⟨paid,N.billed hT raw stock⟩
  exact ⟨ht,bound.trans cap⟩

theorem roster_tour (cuts : PathCuts L T S) (F : Finset (Fin L.m))
    (own : ∀ i ∈ S, PrimaryOwn L F i) (stay : ∀ i ∈ S, Stayed L i)
    {b : PathBoard.Roster} (ok : H.RosterSpec full F code b) :
    ∃ ht : MetricTSP.IsTour (n+1) (Receipt.fromRoster (input q,b,book)),
      cycleCost q ht ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) :=
  H.spine_tour full hT hc hn unit hq eq stock cuts F own stay (H.prepare_valid full hT F ok)

end Reservations.Manuscript.Sparse.Shore.Quoted
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.bridge_tour
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.roster_tour
