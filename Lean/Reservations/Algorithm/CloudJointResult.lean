import CloudJointRoutine
import CloudJointProbe
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing both the connector decisions and final ordinary links

A reconstruction returns uncommitted link candidates and endpoint
lists. The procedure solves the parity tests and reconstructs once
more with the entire answer to read the final ordinary links. -/
namespace Reservations.Paper.Cable

def result {α : Type} (count : α → ℕ) (build : α × History → Routine) (x : α) :=
  let s := solve count build x
  (s,replay (prepare (build (x,s)) s).1)

end Reservations.Paper.Cable

noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Flexible
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable

set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {lev : Fin L.m → ℕ} {ext : Fin L.m → Label (n+1)}
  (V : B.Flexible full lev ext) {α : Type} {s : History} {R : Routine}

local notation "act" => Paper.Cable.read B.sites.card s

structure Reconstruction (a : Fin B.sites.card → Action) (R : Routine) : Prop where
  start : Copies (V.kit a).start R.1.1
  ordinary : ∃ p, ValidRows (V.kit a).first (V.kit a).second (V.kit a).left p ∧
    R.1.2 = (descending B.sitesᶜ.card B.sitesᶜ.card).map p
  special : ∃ p, Prepared (fun i => W.plan.a (B.pick i)) (V.data a).fixedOf
      (fun i => L.U (B.pick i)) (fun i => L.V (B.pick i)) p ∧
    R.2 = (List.finRange B.sites.card).map p

theorem init_correct (spec : V.Reconstruction act R) :
    Copies ((V.kit act).core act) (initEdges s R) := by
  obtain ⟨p,ok,list⟩ := spec.special
  have fixedList : Copies
      (copies univ (fun j => (V.data act).fixedOf j (act j)))
      (R.2.map (Paper.Cable.fixed s)) := by
    rw [list]
    exact copies_map (List.finRange _) _ (ok.fixed_ok s)
  have pair := copies_filter list (Paper.Cable.live s) (·.2.1.1) (ok.live_iff s) ok.cable
  exact (spec.start.append fixedList).append pair

theorem question_correct (spec : V.Reconstruction act R)
    (i : Fin B.sites.card) (size : s.length = i.val) :
    V.Question act i (prepare R s) := by
  obtain ⟨p,ok,list⟩ := spec.special
  have keep : ∀ j, Paper.Cable.skipped s (p j) = true ↔ j ∈ univ.erase i := by
    intro j
    simp [Paper.Cable.skipped,ok.number j,size,Fin.ext_iff]
  have advance : ∀ j, advancing s (p j) = true ↔ j ∈ (activeOf act).filter (· < i) := by
    intro j
    simp only [advancing,Bool.and_eq_true,ok.live_iff s,ok.number j,size,
      decide_eq_true_eq,mem_filter,Fin.lt_def]
  have fixedList := copies_filter list (Paper.Cable.skipped s) (Paper.Cable.fixed s) keep (ok.fixed_ok s)
  have pair := copies_filter list (advancing s) (·.2.1.1) advance ok.cable
  refine ⟨V.init_correct spec,spec.ordinary,(spec.start.append fixedList).append pair,?_,?_⟩
  · simp only [prepare,entry_sides list i size]
    exact ok.left i
  simp only [prepare,entry_sides list i size]
  exact ok.right i

theorem result_correct (count : α → ℕ) (build : α × History → Routine)
    (z : α) (size : count z = B.sites.card)
    (spec : ∀ s : History, s.length ≤ B.sites.card →
      V.Reconstruction (Paper.Cable.read B.sites.card s) (build (z,s))) :
    let answer := result count build z
    let a := Paper.Cable.read B.sites.card answer.1
    answer.1.length = B.sites.card ∧
      (V.certified a).orders.decisions (V.certified a).kept ∧
      Copies (copies univ (V.certified a).kept) answer.2 := by
  let s' := solve count build z
  have len : s'.length = B.sites.card :=
    (length_history _ _ _).trans size
  have final := spec s' len.le
  have decision := V.checked_schedule count (fun x => prepare (build x) x.2) z size
    (fun t i eq => V.question_correct (spec t (by omega)) i eq)
  obtain ⟨p,ok,eq⟩ := final.ordinary
  exact ⟨len,decision,replay_spec (D:=(prepare (build (z,s')) s').1) (V.init_correct final)
    ok eq⟩

end Reservations.Assembly.Discount.Cutoff.Batch.Flexible
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Flexible.result_correct
