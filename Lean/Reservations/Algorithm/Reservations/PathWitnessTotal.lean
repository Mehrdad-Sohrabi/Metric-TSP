import Reservations.PathWitnessPayment
import Reservations.PathTerminalTotal
import Reservations.PathReduction
import Reservations.HighLinks

/-!
# Lemma 6.2 and Section 6.4, the two credits on the common schedule

The charge at every site is indexed by its actual deletion step. The
ordinary-contact count takes every nonprincipal component with such a
contact. This majorizes the count for any choice of one attachment per
component. The same count pays the jump in A and obtains the extra credit.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Region.Schedule
open Paths.Global Grid
set_option maxHeartbeats 3000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : d.Schedules hx)

def sideContacts : Contacts L where
  count i := (SiteWitnesses.ordinarySides (L.localPlan (L.site i)) (L.step i)).card
  reaches := by
    intro i hi
    obtain ⟨D,hd⟩ := card_pos.mp hi
    obtain ⟨_,U,_,ho,V,hv,he⟩ := mem_filter.mp hd
    exact ⟨U,ho,V,hv,he.symm⟩

def cyclicCredit (R : d.Region) := (L.localPlan R).cyclicWitnesses.credit

theorem side_extra :
    L.sideContacts.extra =
      ∑ R, R.price * ∑ s ∈ (L.localPlan R).steps,
        max (((SiteWitnesses.ordinarySides (L.localPlan R) s).card:ℝ)-1) 0 := by
  have h := L.by_region (fun R s => R.price *
    max (((SiteWitnesses.ordinarySides (L.localPlan R) s).card:ℝ)-1) 0)
  simp only [← mul_sum] at h
  exact h

def witnessTotal (W : ∀ R, (L.localPlan R).SiteWitnesses) :=
  ∑ R, R.price * ∑ s ∈ (L.localPlan R).steps, (W R).cost s

/-- The witness part of the incidence lemma for any valid selection.
It also covers repeated witnesses at the same final child. -/
theorem witness_bound (hc : IsMetric c) (r : Fin n)
    (W : ∀ R, (L.localPlan R).SiteWitnesses) :
    L.witnessTotal W + L.counts r (fun R => (W R).credit) + L.sideContacts.extra ≤
      missingMass c x d.u / 2 + 2*L.creationTotal := by
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right
    (above_bound hc hx d) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  rw [L.side_extra,witnessTotal,counts,aboveMass,creationTotal,sum_div,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  rw [mul_div_assoc,mul_left_comm (2:ℝ),← mul_add,← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  exact (W R).region_payment hx r (u := fun s =>
    (SiteWitnesses.ordinarySides (L.localPlan R) s).card) (fun _ _ => le_rfl)

/-- The terminal count including both secondary credits. Here rankFees still
contains the unrefined leaf and articulation costs. -/
theorem credited_terminals (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full) (r : Fin n) :
    L.termRank + L.QC + L.counts r L.cyclicCredit + L.sideContacts.extra ≤
      L.missing + missingMass c x d.u/2 + L.rankFees + L.QX/oddsQ + L.markSum +
        L.HT/(2*thresholdQ) := by
  have h : L.termRank + L.QC + L.counts r L.cyclicCredit + L.sideContacts.extra ≤
      L.missing + aboveMass (d := d)/2 + L.rankFees + L.QX/oddsQ + L.markSum +
        L.HT/(2*thresholdQ) := by
    rw [termRank,QC,counts,L.side_extra,missing,aboveMass,rankFees,QX,markSum,HT,sumFinal,
      sum_div,sum_div,sum_div]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun R _ => ?_
    simp only [mul_div_assoc,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
    have hh := (L.localPlan R).terminal_with_credit hx (full R) r (u := fun s =>
      (SiteWitnesses.ordinarySides (L.localPlan R) s).card) (fun _ _ => le_rfl)
    unfold incidental at hh
    unfold cyclicCredit
    linarith only [hh]
  linarith only [h,above_bound hc hx d]

/-- The coefficient R of Lemma 6.2 pays the excess ordinary contacts
in the jump term of Section 6.4. -/
theorem credited_jump (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full) (r : Fin n) :
    (Column.R:ℝ)*(L.termRank + L.QC + L.counts r L.cyclicCredit) +
      jumpRate * L.sideContacts.total ≤
      (Column.R:ℝ)*(L.missing + missingMass c x d.u/2 + L.rankFees + L.markSum) +
        rq * L.QX + rh * L.HT + Grid.atSites L (jump L) := by
  have h := mul_le_mul_of_nonneg_left (L.credited_terminals hc full r) r_pos.le
  have q : (Column.R:ℝ) * (L.QX / oddsQ) = rq * L.QX := by
    rw [oddsQ,Incidence.odds,rq,div_div_eq_mul_div]
    change (Column.R:ℝ) * (L.QX * (1 - (Column.theta:ℝ)) / Column.theta) = _
    ring
  have e : (Column.R:ℝ) * (L.HT / (2*thresholdQ)) = rh * L.HT := by
    rw [rh]
    change (Column.R:ℝ) * (L.HT / (2*(Column.theta:ℝ))) = _
    ring
  linarith only [h,q,e,L.sideContacts.charge full]

end Reservations.Bands.Schedules
