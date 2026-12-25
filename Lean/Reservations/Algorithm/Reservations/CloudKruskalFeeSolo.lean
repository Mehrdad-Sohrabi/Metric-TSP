import Reservations.SpokeAdvanceSideSolo
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Component payments at an open low step with a single small member

When both ends reach the nonprincipal component, the first member is
large. Its geometric stopping credit then pays at least 0.067, even if
the second member has too much outside mass to be stopped. -/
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

theorem secondary_cap_fee (full : (L.localPlan (L.site i)).Full)
    (hz : (L.trial i).z < (k0:ℝ)) (h1 : (L.step i).increase (L.site i) = 1)
    {a : ℝ} (ha : a ≤ (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V)
    (hm : 0 < a → MissesSide (L.site i) (L.step i)) :
    0.8025 + needyCap L i + high (L.site i) (L.step i) + a ≤
      siteY L L.sideCredit i + savingPair L i := by
  let Q := L.localPlan (L.site i)
  let s := L.step i
  have hs : s ∈ Q.steps := L.in_plan i
  have hh := (Q.high_bounds hx hs).1
  have ho := (Q.bounded hx hs).1
  change a ≤ Q.sideSurcharge s s.V at ha
  change 0.8025 + needyCap L i + high (L.site i) s + a ≤ Q.incidencePay hx s + savingPair L i
  rcases (Q.sideCredit_bounds hx hs).2.eq_or_lt with e|e
  · have hn : needyCap L i ≤ 0.084 := min_le_left ..
    by_cases miss : MissesSide (L.site i) s
    · have hd := Q.missing_deficit hx hs (show s.increase (L.site i) ≠ 0 from
        fun he => zero_ne_one (he.symm.trans h1)) miss
      linarith only [Q.strong_b_payment hx hs h1 e hd,hh,ho,ha,Q.surcharge_bound s hz,
        hn,savingPair_nonneg L i]
    have zero := le_of_not_gt (mt hm miss)
    have large : (y:ℝ) < cutSum x (L.step i).U - 2 :=
      Q.low_double_large hx full hs h1 hz miss
    have order : ¬(L.trial i).left ≤ (L.trial i).right :=
      fun h => large.not_ge (h.trans ((L.selected i).eligible.1.resolve_left large.not_ge))
    have stop : geometricStop L (largerEnd L i) := by
      rw [largerEnd,ite_eq_right order]
      exact tested_stops L i
    have fee : 0.067 ≤ savingPair L i := by
      have bound := Grid.sc_le (by decide +kernel : 67/1000 ≤ gamma*y/2)
      push_cast at bound
      have size : (y:ℝ) ≤ largeEx L i :=
        large.le.trans (le_max_left (L.trial i).left (L.trial i).right)
      have small : 0 ≤ stopSaving L (smallerEnd L i) := by
        rw [stopSaving,endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)]
        exact ite_nonneg (div_nonneg (mul_nonneg gamma_nn (high_small_nn L i)) (by norm_num)) le_rfl
      have saved : stopSaving L (largerEnd L i) = (gamma:ℝ)*largeEx L i/2 := by
        rw [stopSaving,ite_eq_left stop,endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)]
      rw [savingPair,saved]
      linarith only [small,bound,mul_le_mul_of_nonneg_left size gamma_nn]
    linarith only [Q.strong_one_payment hx hs h1 e,hh,ho,zero,hn,fee]
  have hp : Q.assignedLow s s.V ⊆ s.C := by
    intro V hv
    obtain ⟨hu,hv',_⟩ := Q.low_assigned hx full hs hz hv
    exact Q.weak_principal hx hs e (mem_filter.mp hv).1 hu hv'.2.2.1
  rw [sideSurcharge,ite_eq_left hp] at ha
  have hc := one_cap L i
  change needyCap L i ≤ savingPair L i + min 0.129 (1.16 * mateDifference x s) at hc
  linarith only [Q.low_weak_payment hx full hs h1 hz e,hh,ho,hc,ha]

theorem sole_side_fee (rx : RationalData x) (full : (L.localPlan (L.site i)).Full)
    (hi : soleOpen L i) :
    soleDue L rx i - componentFees L i + 0.062563*((L.step i).increase (L.site i):ℝ) ≤ 0 := by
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
    have hb := secondary_cap_fee full hi.1 h.2 h₀ (fun h => (lt_irrefl _ h).elim)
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
    rw [h.2,Nat.cast_one]
    linarith only [hb,hs,hM,hi',unusedFixed_nonneg L i]
  rw [componentFees]
  linarith only [Nat.cast_nonneg (α:=ℝ) ((L.step i).increase (L.site i))]

theorem reverse_side_fee (rx : RationalData x) (full : (L.localPlan (L.site i)).Full)
    (hi : soleReverse L i) (hn : ¬L.Principal i) :
    reverseDue L rx i + 0.062563*((L.step i).increase (L.site i):ℝ) ≤ 0 := by
  have hw := wide_surcharge_bound rx hi
  have hk := keep_if_closed (reverse_open hi) (fun h => hn h.1)
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have hG := Grid.sc_le (by decide +kernel : Sites.G₂credit ≤ 34/100)
  push_cast at hG
  have hd : reverseDemand L i ≤ 0.52 + 0.49*high (L.site i) (L.step i) := by
    rw [reverseDemand,ite_eq_left hk]
    linarith only [hG,(open_scalars L i (reverse_open hi)).1]
  have hM : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
    linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
  rw [reverseDue]
  by_cases h1 : (L.step i).increase (L.site i) = 1
  · have hb := secondary_cap_fee full hi.1 h1 le_rfl (reverse_surcharge_misses full hi h1)
    rw [h1,Nat.cast_one]
    linarith only [hb,hw,hd,hh,hM,unusedFixed_nonneg L i]
  have h2 : 2 ≤ (L.step i).increase (L.site i) := by
    change (L.step i).increase (L.site i) ≠ 0 at hn
    omega
  have hf : 0.062563*((L.step i).increase (L.site i):ℝ) ≤ componentFees L i := by
    rw [componentFees]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  linarith only [secondary_multiple L i h2,secondary_simple L i full (reverse_open hi) hn,
    (L.localPlan (L.site i)).surcharge_bound (L.step i) hi.1,hf,hh,hM,hd,hw,
    show needyCap L i ≤ 0.084 from min_le_left ..,savingPair_nonneg L i,unusedFixed_nonneg L i]

end Reservations.Assembly
#print axioms Reservations.Assembly.sole_side_fee
#print axioms Reservations.Assembly.reverse_side_fee

