import CloudJointPaidRows
import CloudJointBridgeDone
import CloudJointSpineDone
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact paying graph for the two adaptive batches -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable
set_option maxHeartbeats 1100000
set_option maxRecDepth 8900
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}
  (N : B.Network full h) (hT : Bands.Greedy L.priorityKey T)
  {D : Dispatch} {ans : History × Rows}

theorem paid (ok : N.InputAt (Paper.Cable.read B.sites.card ans.1) D)
    (kept : Copies (copies univ ((N.play hT).certified
      (Paper.Cable.read B.sites.card ans.1)).kept) ans.2) :
    let kit := (N.play hT).certified (Paper.Cable.read B.sites.card ans.1)
    Copies (kit.tests.keep kit.kept) (paidRows (unpack (fill D ans.1)) ans) := by
  have base := (N.play hT).init_correct (N.reconstructed hT (N.fill_spec hT ok))
  exact base.append kept
end Reservations.Assembly.Discount.Cutoff.Batch.Network

namespace Reservations.Manuscript.Sparse.Shore.Quoted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle Paper.Cable
set_option maxHeartbeats 1300000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {S : Finset (Fin L.m)} {pay : Fin L.m → ℝ}
  (H : Quoted W pay S) (full : ∀ R, (L.localPlan R).Full)
  (hT : Bands.Greedy L.priorityKey T) {code : ℤ ↪ ℕ}

theorem bridge_rows (miss : ∀ i ∈ S, ¬Stayed L i) (hc : IsMetric c)
    (hn : 2 ≤ n) (unit : lpCost c x = 1) {b : Board.Board}
    (ok : (H.bridges full hT miss).BoardSpec code b) :
    let N := H.bridges full hT miss
    let a := Paper.Cable.read H.batch.sites.card (Board.run b).1
    let kit := (N.play hT).certified a
    Copies (kit.tests.keep kit.kept) (Board.paying b) ∧ kit.orders.decisions kit.kept ∧
      N.replayPrice hT a ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) := by
  obtain ⟨_,kept,dec,_,cap⟩ := H.bridge_machine full hT miss hc hn unit ok
  have raw := (H.bridges full hT miss).agenda_valid (fun _ => rfl)
    (fun _ _ => rfl) ok (Board.run b).1
  exact ⟨(H.bridges full hT miss).paid hT (ans:=Board.run b) raw kept,dec,cap⟩

theorem spine_rows (cuts : PathCuts L T S) (F : Finset (Fin L.m))
    (own : ∀ i ∈ S, PrimaryOwn L F i) (stay : ∀ i ∈ S, Stayed L i) (hc : IsMetric c)
    (hn : 2 ≤ n) (unit : lpCost c x = 1) {b : PathBoard.Plan}
    (ok : H.PlanSpec full F code b) :
    let N := H.splitTrees full hT cuts F own
    let a := Paper.Cable.read H.batch.sites.card (PathBoard.run b).1
    let kit := (N.play hT).certified a
    Copies (kit.tests.keep kit.kept) (PathBoard.paying b) ∧ kit.orders.decisions kit.kept ∧
      N.replayPrice hT a ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) := by
  obtain ⟨_,kept,dec,_,cap⟩ := H.spine_machine full hT cuts F own ok stay hc hn unit
  have raw := H.dispatch_valid full hT cuts F own ok (PathBoard.run b).1
  exact ⟨(H.splitTrees full hT cuts F own).paid hT (ans:=PathBoard.run b) raw kept,dec,cap⟩
end Reservations.Manuscript.Sparse.Shore.Quoted
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.bridge_rows
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.spine_rows
