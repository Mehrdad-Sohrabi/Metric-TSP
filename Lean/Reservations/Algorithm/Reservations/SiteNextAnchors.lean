import Reservations.SiteNextBill
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Existence, survival and uniqueness of both physical anchors (§12.5)

The interval contact estimate uses the outside and above-interval
mass together. Every site still requesting a positive connector
payment meets one of the two farthest-contact tests.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
open Bands.Region.Schedule
variable {i : Fin L.m}

def anchorMass (L : d.Schedules hx) (i : Fin L.m) :=
  1 - (Column.fH:ℝ) - if farLoss (L.site i) (L.step i) ≤ 0.05 then 0.05 else 0.063

theorem mass_bound (L : d.Schedules hx) (i : Fin L.m) : 0.68 ≤ anchorMass L i := by
  unfold anchorMass
  split <;> norm_num [Column.fH]

theorem needed_class (pay : 0 < farDue L i) : farClass L i := by
  by_contra no
  rw [farDue,ite_eq_right no] at pay
  exact pay.not_ge (min_le_left _ _)

theorem anchor_final (hi : farClass L i) {U A : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    (ha : A ∈ L.contactsAt i U) (mass : anchorMass L i ≤ (L.site i).link U A) :
    A ∈ (L.localPlan (L.site i)).final := by
  by_contra off
  have le := (L.localPlan (L.site i)).later_mate_gap hx (L.in_plan i)
    (direct_off L hi.1.2.1).1 hu (mem_filter.mp ha).1 off
  have enough := (mass_bound L i).trans mass
  linarith only [le,enough,hi.1.2.2.1,(L.localPlan _).mateDifference_nn (L.in_plan i)]

theorem heavy_contacts (hi : farClass L i) (full : (L.localPlan (L.site i)).Full) :
    (∃! X, X ∈ L.contactsAt i (L.step i).U ∧ anchorMass L i ≤ (L.site i).link (L.step i).U X) ∧
    (∃! Y, Y ∈ L.contactsAt i (L.step i).V ∧ anchorMass L i ≤ (L.site i).link (L.step i).V Y) := by
  obtain ⟨a,_,_,_⟩ := connector_inputs L i hi.1
  obtain ⟨low,high⟩ := (L.localPlan _).xw_loss hx (L.in_plan i)
  by_cases tiny : farLoss (L.site i) (L.step i) ≤ 0.05
  · simp only [anchorMass,ite_eq_left tiny]
    exact ⟨L.anchorU_exists_unique hx full a.toAnchor (low.trans tiny),
      L.anchorW_exists_unique_paper hx full a.rate_high
        ((le_max_right _ _).trans hi.1.2.2.2.2.2.1.le) (high.trans tiny)⟩
  have small := hi.2.2.resolve_left tiny
  simp only [anchorMass,ite_eq_right tiny]
  exact ⟨L.anchorU_exists_unique_small hx full a.rate_high
    ((le_max_left _ _).trans small.le) (low.trans hi.2.1.le),
    L.anchorW_exists_unique_small hx full a.rate_high
    ((le_max_right _ _).trans small.le) (high.trans hi.2.1.le)⟩

theorem anchor_exists (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    ∃! X, X ∈ L.finalContactsAt i U ∧ anchorMass L i ≤ (L.site i).link U X := by
  have heavy : ∃! X, X ∈ L.contactsAt i U ∧ anchorMass L i ≤ (L.site i).link U X := by
    rcases mem_insert.mp hu with h|h
    · exact h.symm ▸ (heavy_contacts hi full).1
    · exact (mem_singleton.mp h).symm ▸ (heavy_contacts hi full).2
  obtain ⟨X,⟨visible,mass⟩,unique⟩ := heavy
  exact ⟨X,⟨mem_filter.mpr ⟨visible,anchor_final hi hu visible mass⟩,mass⟩,
    fun Y h => unique Y ⟨L.final_sub _ _ h.1,h.2⟩⟩

def chooseAnchor (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) : L.Anchor i U (anchorMass L i) :=
  let z := (anchor_exists hi full hu).exists
  ⟨z.choose,z.choose_spec.1,z.choose_spec.2⟩

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.anchor_exists
#print axioms Reservations.Assembly.Discount.Cutoff.chooseAnchor
