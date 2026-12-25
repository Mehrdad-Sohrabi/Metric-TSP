import Reservations.CloudJointScheduledTour
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Allowed sets for every action in a marker layout

Each action has a fixed list of allowed edges. Interleaving the
restorations preserves every edge of that list. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Orient.Timed
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 780000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
  (F : Finset (Fin L.m))
local notation "P" => Rotation.plan W F
local notation "D" => layout B full F
variable (cut : (layout B full F).Staged (bandNum L) W.plan.b)
local notation "V" => valid B full F cut

theorem static_sets (a : Fin B.sites.card → Action) (l : Fin B.sites.card) :
    ((V).tests a).S l = (D).S l (a l) := by
  change (D).timedAllowed ((D).place (bandNum L)) ((D).ticket (bandNum L)) a l = _
  by_cases on : a l = .on
  · exact (cut.allowed_on on).trans (by rw [on])
  have cc : (P).C = L.C := W.principal
  by_cases hl : a l = .offLeft
  · apply cut.allowed_offLeft a hl
    intro f hf
    change Links ((P).U (B.pick l)) ((P).W (B.pick l) ∪ (P).C (B.pick l)) f
    by_cases h : B.pick l ∈ F
    · obtain ⟨u,v,_⟩ := Rotation.rotated W h
      simp only [layout,hl,ite_eq_left h] at hf
      rw [u,v,cc]
      exact (mem_filter.mp hf).2
    obtain ⟨u,v,_⟩ := unchanged W h
    simp only [layout,hl,ite_eq_right h] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have hr : a l = .offRight := by cases ha : a l <;> simp_all
  apply cut.allowed_offRight a hr
  intro f hf
  change Links ((P).W (B.pick l)) ((P).U (B.pick l) ∪ (P).C (B.pick l)) f
  by_cases h : B.pick l ∈ F
  · obtain ⟨u,v,_⟩ := Rotation.rotated W h
    simp only [layout,hr,ite_eq_left h] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  obtain ⟨u,v,_⟩ := unchanged W h
  simp only [layout,hr,ite_eq_right h] at hf
  rw [u,v,cc]
  exact (mem_filter.mp hf).2

end Reservations.Assembly.Discount.Cutoff.Orient.Timed
#print axioms Reservations.Assembly.Discount.Cutoff.Orient.Timed.static_sets
