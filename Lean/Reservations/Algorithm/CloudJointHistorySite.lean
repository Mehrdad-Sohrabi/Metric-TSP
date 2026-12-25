import CloudJointHistory
import Reservations.CloudJointCausal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A list implementation of the causal site schedule

All test outcomes, including ties, are fixed by the two parity bits.
A probe only needs to be specified at histories shorter than the
number of sites. -/
namespace Reservations.Paper.Cable
open Incidence.Plan.Attachments.Connectors

def flags (l r : ℕ) : Bits := (!decide (Even l), !decide (Even r))

theorem flags_eq (l r : ℕ) : decode (flags l r) = choice l r := by
  by_cases h : Even l
  · by_cases j : Even r <;> simp [flags,decode,choice,h,j]
  simp [flags,decode,choice,h]

end Reservations.Paper.Cable

noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Flexible
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable

set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {lev : Fin L.m → ℕ} {ext : Fin L.m → Label (n+1)}
  (V : B.Flexible full lev ext) {α : Type} (count : α → ℕ)
  (probe : α × History → Bits) (a : α)

def Reports : Prop := ∀ s : History, ∀ i : Fin B.sites.card, s.length = i.val →
  probe (a,s) = flags
    (V.tally (Paper.Cable.read B.sites.card s) i (L.U (B.pick i)))
    (V.tally (Paper.Cable.read B.sites.card s) i (L.V (B.pick i)))

theorem site_answer (size : count a = B.sites.card) (spec : V.Reports probe a)
    (seed : Fin B.sites.card → Action) :
    Paper.Cable.read B.sites.card (compute count probe a) = (V.schedule seed).answer := by
  refine compute_spec count probe a V.visible (fun x y i => V.causal x y i) ?_ size seed
  intro s i eq
  rw [spec s i eq,flags_eq]
  rfl

theorem site_decisions (size : count a = B.sites.card) (spec : V.Reports probe a) :
    let ans := Paper.Cable.read B.sites.card (compute count probe a)
    (V.certified ans).orders.decisions (V.certified ans).kept := by
  rw [V.site_answer count probe a size spec default]
  exact (V.scheduled default).2

end Reservations.Assembly.Discount.Cutoff.Batch.Flexible
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Flexible.site_decisions
