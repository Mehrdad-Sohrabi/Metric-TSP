import Reservations.SpokeAdvanceWide
import Reservations.SpokeAdvanceSidePayment
import Reservations.SiteReversePrimary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Settlement for sole-needy secondary sites

The weak estimate keeps the difference in outside masses, which pays
the capped part of the sole charge. For an outside assignment the small
first member must miss the secondary component.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w
open Exterior.Controls.Region (φ phiBill)

theorem wide_surcharge_bound (rx : RationalData x) (h : soleReverse L i) :
    wideSurcharge L rx i ≤ 0.204 := by
  rw [wideSurcharge]
  split
  next hw =>
    obtain ⟨_,_,_,_,_,ha⟩ := low_domain L rx i h.1
    have hl := mixed_exterior (reverse_large rx h) ha
    have hu := Grid.sc_le (Sites.wide_mixed (e := exactLarge L rx i)
      (Rat.cast_le.mp ((exactLarge_cast L rx i).trans_le hw.2)))
    rw [halfExterior,baseExterior,exactLarge_cast,low_plain_eq h.2.1
      ((exactLarge_cast L rx i).symm.trans_le (Rat.cast_le.mpr ha))] at hl
    push_cast at hu
    rw [exactLarge_cast,
      show Sites.cQ = cQ from rfl,show Sites.χ = chi from rfl,
      show (Sites.φ:ℝ) = φ by norm_num [Sites.φ,φ],show Sites.γ = gamma from rfl] at hu
    linarith only [hu,hl]
  norm_num

theorem one_cap (L : D.Schedules hx) (i : Fin L.m) :
    needyCap L i ≤ savingPair L i + min 0.129 (1.16 * mateDifference x (L.step i)) := by
  rw [add_min]
  exact le_min (by linarith only [show needyCap L i ≤ 0.084 from min_le_left ..,
      savingPair_nonneg L i])
    (by linarith only [needy_cap_discharge L i,(L.localPlan _).mateDifference_nn (L.in_plan i)])

theorem secondary_cap (full : (L.localPlan (L.site i)).Full)
    (hz : (L.trial i).z < (k0:ℝ)) (h1 : (L.step i).increase (L.site i) = 1)
    {a : ℝ} (ha : a ≤ (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V)
    (hm : 0 < a → MissesSide (L.site i) (L.step i)) :
    0.75 + needyCap L i + high (L.site i) (L.step i) + a ≤
      siteY L L.sideCredit i + savingPair L i := by
  let Q := L.localPlan (L.site i)
  let s := L.step i
  have hs : s ∈ Q.steps := L.in_plan i
  have hh := (Q.high_bounds hx hs).1
  have ho := (Q.bounded hx hs).1
  change a ≤ Q.sideSurcharge s s.V at ha
  change 0.75 + needyCap L i + high (L.site i) s + a ≤ Q.incidencePay hx s + savingPair L i
  rcases (Q.sideCredit_bounds hx hs).2.eq_or_lt with e|e
  · have hn : needyCap L i ≤ 0.084 := min_le_left ..
    rcases lt_or_ge 0 a with h|h
    · have hd := Q.missing_deficit hx hs (show s.increase (L.site i) ≠ 0 from
        fun he => zero_ne_one (he.symm.trans h1)) (hm h)
      linarith only [Q.strong_b_payment hx hs h1 e hd,hh,ho,ha,Q.surcharge_bound s hz,
        hn,savingPair_nonneg L i]
    linarith only [Q.strong_one_payment hx hs h1 e,hh,ho,h,hn,savingPair_nonneg L i]
  have hp : Q.assignedLow s s.V ⊆ s.C := by
    intro V hv
    obtain ⟨hu,hv',_⟩ := Q.low_assigned hx full hs hz hv
    exact Q.weak_principal hx hs e (mem_filter.mp hv).1 hu hv'.2.2.1
  rw [sideSurcharge,ite_eq_left hp] at ha
  have hc := one_cap L i
  change needyCap L i ≤ savingPair L i + min 0.129 (1.16 * mateDifference x s) at hc
  linarith only [Q.low_weak_payment hx full hs h1 hz e,hh,ho,hc,ha]

theorem sole_side_paid (rx : RationalData x) (full : (L.localPlan (L.site i)).Full)
    (hi : soleOpen L i) :
    soleDue L rx i - componentFees L i ≤ 0 := by
  rw [soleDue]
  split
  next h =>
    let Q := L.localPlan (L.site i)
    let s := L.step i
    have h₀ : 0 ≤ Q.sideSurcharge s s.V := by
      rw [sideSurcharge]
      split
      · exact le_rfl
      rw [Grid.incrementCap]
      exact mul_nonneg (by exact_mod_cast
        (by decide +kernel : (0:ℚ) ≤ Column.cQ * Grid.scQ))
        (Incidence.paperPolicy.nonneg.trans (L.valid i).2.2.2)
    have hb := secondary_cap full hi.1 h.2 h₀ (fun h => (lt_irrefl _ h).elim)
    have hd : (gamma:ℝ)*shortLoss L i ≤ 0.18 + 0.49*high (L.site i) (L.step i) :=
      (open_scalars L i (sole_open hi)).1
    have hH := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
    have hG := Grid.sc_le (by decide +kernel : Sites.G ≤ 554/1000)
    push_cast at hG
    have hf := mul_nonneg gamma_nn (freeOutput_bounds L i (smallerEnd L i)).1
    have hs : soleCharge L i ≤ 0.734 + needyCap L i + high (L.site i) (L.step i) := by
      rw [soleCharge]
      linarith only [hH,hG,hf,hd,mul_le_mul_of_nonneg_right needy_rates.2.1 hH]
    have hM : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
      linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
    have hi' := min_le_right (0.45:ℝ) (soleCharge L i + componentFees L i -
      siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i - savingPair L i)
    linarith only [hb,hs,hM,hi',unusedFixed_nonneg L i]
  have h : 0 ≤ componentFees L i := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  linarith only [h]

theorem reverse_surcharge_misses (full : (L.localPlan (L.site i)).Full)
    (hi : soleReverse L i) (h1 : (L.step i).increase (L.site i) = 1)
    (ha : 0 < (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V) :
    MissesSide (L.site i) (L.step i) := by
  have hu : smallerEnd L i = (L.step i).U := by
    rw [smallerEnd]
    split
    · rfl
    next h =>
      have hv : unassigned L i (L.V i) := by
        have hh := hi.2.2.1
        rw [smallAssigned,smallerEnd,ite_eq_right h] at hh
        exact hh
      exact (ha.ne (no_unassigned_charge hv).symm).elim
  apply (L.localPlan _).first_misses hx full (L.in_plan i) h1 hi.1
  rw [← hu]
  exact (smallerEnd_spec L i).2.trans_le (high_small_bound L i)

theorem reverse_side_paid (rx : RationalData x) (full : (L.localPlan (L.site i)).Full)
    (hi : soleReverse L i) (hn : ¬L.Principal i) :
    reverseDue L rx i ≤ 0 := by
  have hw := wide_surcharge_bound rx hi
  have hk := keep_if_closed (reverse_open hi) (fun h => hn h.1)
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have hG := Grid.sc_le (by decide +kernel : Sites.G₂credit ≤ 36/100)
  push_cast at hG
  have hd : reverseDemand L i ≤ 0.54 + 0.49*high (L.site i) (L.step i) := by
    rw [reverseDemand,ite_eq_left hk]
    linarith only [hG,(open_scalars L i (reverse_open hi)).1]
  have hM : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
    linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
  rw [reverseDue]
  by_cases h1 : (L.step i).increase (L.site i) = 1
  · have hb := secondary_cap full hi.1 h1 le_rfl (reverse_surcharge_misses full hi h1)
    linarith only [hb,hw,hd,hh,hM,unusedFixed_nonneg L i]
  have h2 : 2 ≤ (L.step i).increase (L.site i) := by
    change (L.step i).increase (L.site i) ≠ 0 at hn
    omega
  have hf : 0 ≤ componentFees L i := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  linarith only [secondary_multiple L i h2,secondary_simple L i full (reverse_open hi) hn,
    (L.localPlan (L.site i)).surcharge_bound (L.step i) hi.1,hf,hh,hM,hd,hw,
    show needyCap L i ≤ 0.084 from min_le_left ..,savingPair_nonneg L i,unusedFixed_nonneg L i]

end Reservations.Assembly
#print axioms Reservations.Assembly.reverse_side_paid
#print axioms Reservations.Assembly.sole_side_paid
