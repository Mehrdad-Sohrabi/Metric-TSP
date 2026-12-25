import Reservations.SiteNextTariff
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# A finite common price for the split and later-contact comparisons

One mixed plan suffices for the larger of their certified gains. The
recorded labels are the displaced link and the two anchor links. The
ordinary positions, restoration order and connectivity witnesses are
only needed in the admissibility test. The maximum is for existence.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}

abbrev Ticket (L : d.Schedules hx) := Fin L.m × Label (n+1) × Label (n+1) × Label (n+1)

def tickets (D : SiteData W.plan m k) : Finset (Ticket L) :=
  univ.image fun l => (D.site l,D.e l,D.keepOn l,D.reserveOn l)

def memberGain (W : Realized L T) (r : Ticket L) : ℝ :=
  let i := r.1
  Windows.clipped d (W.plan.b i) - W.plan.oldIncome x (Windows.clipped d) i -
    L.adjustedUnit i * (1 - (L.step i).rate x) +
    L.adjustedUnit i * (premiumCap L i r.2.1 -
      (L.memberDeficit i + anchorFee L i r.2.2.1 + anchorFee L i r.2.2.2))

def valueAt (W : Realized L T) (s : Finset (Ticket L)) := ∑ l ∈ s, memberGain W l

theorem value_tickets (D : SiteData W.plan m k) :
    valueAt W (tickets D) = increment D := by
  unfold valueAt tickets
  rw [sum_image,increment,←sum_add_distrib]
  · rfl
  intro l _ j _ eq
  exact D.anti.injective (congrArg Prod.fst eq)

def admissible (W : Realized L T) (s : Finset (Ticket L)) : Prop :=
  s = ∅ ∨ ∃ m k, ∃ D : SiteData W.plan m k, Routed D ∧ SiteValidMix D ∧ s = tickets D

theorem best_finite (W : Realized L T) :
    ∃ s, admissible W s ∧ ∀ t, admissible W t → valueAt W t ≤ valueAt W s := by
  let F := univ.filter (admissible W)
  have h : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,.inl rfl⟩⟩
  obtain ⟨s,hs,high⟩ := exists_max_image F (valueAt W) h
  exact ⟨s,(mem_filter.mp hs).2,fun t ht => high _ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

def offerGain (W : Realized L T) := valueAt W (best_finite W).choose

theorem offer_nn (W : Realized L T) : 0 ≤ offerGain W := by
  have hh := (best_finite W).choose_spec.2 ∅ (.inl rfl)
  simpa only [valueAt,sum_empty,offerGain] using hh

theorem offer_ge (R : Routed D) (V : SiteValidMix D) : increment D ≤ offerGain W := by
  rw [←value_tickets]
  exact (best_finite W).choose_spec.2 _ (.inr ⟨_,_,D,R,V,rfl⟩)

theorem offer_price (W : Realized L T) (hn : 3 ≤ n+1)
    (hc : IsMetric c) (unit : lpCost c x = 1) :
    TourAt c (W.plan.oldPrice x (Windows.clipped d) + 1/2 - offerGain W) := by
  unfold offerGain
  rcases (best_finite W).choose_spec.1 with he | ⟨_,_,D,R,V,he⟩
  · rw [he,valueAt,sum_empty,sub_zero]
    have h := W.plan.tour hn hc hx (Windows.clipped d) (fun e => d.adjusted_ge (c e))
    rw [unit] at h
    apply h.mono
    unfold oldPrice oldIncome
    exact le_of_eq (by ring)
  rw [he,value_tickets]
  exact routed_tour R V hn hc unit

theorem offer_bound (W : Realized L T) (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (hK : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T) :
    let g := metricData hn hc hx unit hK
    TourAt c (3/2 + g.D d.u - (baseline W (g.H d.u)).full -
      L.joint hc - W.bonus - offerGain W) := by
  intro g
  have h := price_floor W hn hc unit hK hT
  apply (offer_price W hn hc unit).mono
  dsimp only [g]
  linarith only [h]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.offer_ge
#print axioms Reservations.Assembly.Discount.Cutoff.offer_bound
