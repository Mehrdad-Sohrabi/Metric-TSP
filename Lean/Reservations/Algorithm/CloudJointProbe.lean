import CloudJointReplay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Both parity bits for a reconstructed connector

The tested links exclude the fixed link at the current site and include
all earlier active pairs. Ordinary retained links are added by replay. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Flexible
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable

set_option maxHeartbeats 1050000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {lev : Fin L.m → ℕ} {ext : Fin L.m → Label (n+1)}
  (V : B.Flexible full lev ext) {α : Type} {a : Fin B.sites.card → Action}
  {i : Fin B.sites.card} {D : Query}

structure Question (a : Fin B.sites.card → Action) (i : Fin B.sites.card) (D : Query) : Prop where
  start : Copies ((V.kit a).core a) D.1.1
  ordinary : ∃ p, ValidRows (V.kit a).first (V.kit a).second (V.kit a).left p ∧
    D.1.2 = (descending B.sitesᶜ.card B.sitesᶜ.card).map p
  earlier : Copies ((V.kit a).start +
    copies (univ.erase i) (fun j => (V.data a).fixedOf j (a j)) +
    copies ((activeOf a).filter (· < i)) (fun j => W.plan.a (B.pick j))) D.2.1
  left : Side (L.U (B.pick i)) D.2.2.1
  right : Side (L.V (B.pick i)) D.2.2.2

theorem bit_tally (Q : V.Question a i D) {X : Piece (n+1)} {Y : City} (side : Side X Y) :
    odd Y (D.2.1 ++ Paper.Cable.replay D.1) = !decide (Even (V.tally a i X)) := by
  obtain ⟨p,rows,list⟩ := Q.ordinary
  have kept : Copies (copies univ (V.certified a).kept) (Paper.Cable.replay D.1) :=
    replay_spec Q.start rows list
  rw [(Q.earlier.append kept).odd_eq side]
  have count : crossings X (copies ((activeOf a).filter (· < i))
        (fun j => W.plan.a (B.pick j))) =
      ((activeOf a).filter fun j => j < i ∧ W.plan.a (B.pick j) ∈ cutEdges X).card := by
    rw [crossings_copies,←sum_filter,filter_filter]
    simp
  rw [tally,SiteData.Certified.outside,crossings_add',crossings_add',count,
    crossings_add' X (_ + _) (copies univ (V.certified a).kept),Nat.add_right_comm]

theorem checked_schedule (count : α → ℕ) (build : α × History → Query)
    (z : α) (size : count z = B.sites.card)
    (spec : ∀ s : History, ∀ i : Fin B.sites.card, s.length = i.val →
      V.Question (Paper.Cable.read B.sites.card s) i (build (z,s))) :
    let a := Paper.Cable.read B.sites.card (compute count (fun x => check (build x)) z)
    (V.certified a).orders.decisions (V.certified a).kept := by
  refine V.site_decisions count (fun x => check (build x)) z size ?_
  intro s i eq
  have Q := spec s i eq
  exact Prod.ext (V.bit_tally Q Q.left) (V.bit_tally Q Q.right)

end Reservations.Assembly.Discount.Cutoff.Batch.Flexible
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Flexible.checked_schedule
