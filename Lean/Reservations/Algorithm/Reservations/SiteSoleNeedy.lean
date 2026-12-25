import Reservations.SiteSoleTwo
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Paying the sole selected needy member from incidence credit in §12. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1700000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)} {Z : SiteRequests L}
local notation "𝒵" => fundedRequests L p q t l w




theorem needy_cap_discharge (L : D.Schedules hx) (i : Fin L.m) :
    needyCap L i ≤ savingPair L i + mateDifference x (L.step i) := by
  by_cases hd : mateDifference x (L.step i) ≤ (L.trial i).z
  · have hi : needyCap L i ≤ singleCap L i := min_le_min (by norm_num) le_rfl
    linarith only [hi,single_cap_paid L i hd,(L.localPlan _).mateDifference_nn (L.in_plan i)]
  linarith only [hd,(L.valid i).2.2.2,show (0.16:ℝ) ≤ f by norm_num [f],savingPair_nonneg L i,
    show needyCap L i ≤ 0.084 from min_le_left ..]

theorem sole_simple (L : D.Schedules hx) (i : Fin L.m) :
    soleCharge L i ≤ 0.554 + needyCap L i + 0.735*shortLoss L i := by
  have hg := Grid.sc_le (by decide +kernel : Sites.G ≤ 554/1000)
  push_cast at hg
  have ht : high (L.site i) (L.step i) ≤ shortLoss L i :=
    le_add_of_nonneg_left (L.valid i).2.1
  rw [soleCharge]
  linarith only [hg,mul_nonneg gamma_nn (freeOutput_bounds L i (smallerEnd L i)).1,
    mul_le_mul_of_nonneg_left ht gamma_nn,
    mul_le_mul_of_nonneg_right needy_rates.2.1 (shortLoss_nn L i)]

theorem sole_final (L : D.Schedules hx) (i : Fin L.m)
    (he : eligibleEnd L i (smallerEnd L i)) (ho : offersFinal L i (smallerEnd L i)) :
    soleCharge L i ≤ siteY L L.sideCredit i + savingPair L i := by
  have hf : freeOutput L i (smallerEnd L i) = 1-(fH:ℝ)-missingAt L i (smallerEnd L i) :=
    ite_eq_left ⟨he,ho⟩
  have hg : (Sites.G:ℝ) = 3*(gamma:ℝ)*(1-(fH:ℝ))/2 := by
    rw [Sites.G]; push_cast; rfl
  have ht : high (L.site i) (L.step i) ≤ shortLoss L i :=
    le_add_of_nonneg_left (L.valid i).2.1
  have h₀ := shortLoss_nn L i
  have h₁ := (L.localPlan _).mateDifference_nn (L.in_plan i)
  rw [soleCharge,hf,hg]
  linarith only [h₀,h₁,primary_simple L i he.2.1,needy_cap_discharge L i,
    farLoss_eq L i,missingAt_le L i (smallerEnd L i),mul_le_mul_of_nonneg_left ht gamma_nn,
    mul_le_mul_of_nonneg_right needy_rates.2.1 h₀,
    mul_le_mul_of_nonneg_right needy_rates.2.1 (missingAt_nn L i (smallerEnd L i))]

theorem sole_primary (full : (L.localPlan (L.site i)).Full) (h : soleOpen L i)
    (hs : smallAssigned L i = false) (hp : L.Principal i) :
    soleCharge L i ≤ siteY L L.sideCredit i + savingPair L i := by
  have he := sole_simple L i
  have hc : needyCap L i ≤ 0.084 := min_le_left ..
  have hs₀ := shortLoss_nn L i
  have hh := savingPair_nonneg L i
  by_cases hd : (L.localPlan (L.site i)).D ≤ 0
  · linarith only [he,hc,hs₀,hh,zero_simple L i hp hd]
  have hn : openPrimary L i := ⟨hp,lt_of_not_ge hd⟩
  let U := smallerEnd L i
  by_cases hm : missingAt L i U ≤ (Column.theta:ℝ)
  · have ha : eligibleEnd L i U := ⟨sole_open h,hn,
      ⟨(smallerEnd_spec L i).1,hs,(smallerEnd_spec L i).2.trans_le (high_small_bound L i)⟩,hm⟩
    by_cases ho : offersFinal L i U
    · exact sole_final L i ha ho
    have h' : shortLoss L i ≤ missingAt L i U := by
      rw [missingAt]; split; exact le_rfl
      rw [farLoss_eq]; exact le_add_of_nonneg_right ((L.localPlan _).mateDifference_nn (L.in_plan i))
    linarith only [he,hc,hh,hm,h',later_simple L i full ha ho,needy_rates.2.2.2.1]
  have hf := missingAt_le L i U
  rw [farLoss_eq] at hf
  have hb := primary_simple L i hn
  have hd' := (L.localPlan _).mateDifference_nn (L.in_plan i)
  by_cases hl : mateDifference x (L.step i) ≤ (L.trial i).z
  · have hi : needyCap L i ≤ singleCap L i := min_le_min (by norm_num) le_rfl
    linarith only [hm,hf,hb,hd',hi,single_cap_paid L i hl,he,needy_rates.2.2.1]
  linarith only [hm,hf,hb,hl,hc,he,hh,needy_rates.2.2.1,(L.valid i).2.2.2,
    show (0.16:ℝ) ≤ f by norm_num [f]]

def soleDue (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  if smallAssigned L i = false ∧ (L.step i).increase (L.site i) = 1 then
    min 0.45 (soleCharge L i + componentFees L i - siteY L L.sideCredit i -
      unusedFixed L i - lowMargin L rx (smallAssigned L i) i - savingPair L i)
  else 0

theorem sole_open_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) :
    extraPrice rx H E a (supplement L rx) i + componentFees L i ≤ soleDue L rx i := by
  rw [soleDue]
  by_cases hs : smallAssigned L i = true
  · rw [ite_eq_right (fun he => Bool.false_ne_true (he.1.symm.trans hs))]
    exact sole_assigned_paid H E ha full hq hw h hs
  have hs' := Bool.eq_false_iff.mpr hs
  have he := sole_two_price H E ha full hq hw h hs'
  have hv : unassigned L i (L.V i) := by
    have hb : unassigned L i (smallerEnd L i) := hs'
    have hl : unassigned L i (largerEnd L i) := h.2.2
    rw [smallerEnd] at hb
    rw [largerEnd] at hl
    split at hb <;> rename_i H'
    · rw [ite_eq_left H'] at hl; exact hl
    exact hb
  have hno := no_unassigned_charge hv
  rw [hno] at he
  have hu := unusedFixed_nonneg L i
  have hm : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
    linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
  by_cases hp : L.Principal i
  · have hz : (L.step i).increase (L.site i) = 0 := hp
    rw [ite_eq_right (fun h => zero_ne_one (hz.symm.trans h.2)),componentFees,hz,Nat.cast_zero,mul_zero]
    linarith only [he,hm,hu,sole_primary (full _) h hs' hp]
  have hb := secondary_simple L i (full _) (sole_open h) hp
  rw [hno] at hb
  have h0 := savingPair_nonneg L i
  have hc : needyCap L i ≤ 0.084 := min_le_left ..
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have ht : shortLoss L i ≤ 0.366+high (L.site i) (L.step i) :=
    add_le_add_left ((L.valid i).2.2.1.trans needy_rates.2.2.2.1) _
  have h₀ := sole_simple L i
  split
  · exact le_min (by linarith only [he,hm,hu,hb,h0,hc,hh,ht,h₀]) (by linarith only [he])
  next h1 =>
    have hq' : 2 ≤ (L.step i).increase (L.site i) := by
      have hn : (L.step i).increase (L.site i) ≠ 1 := fun h => h1 ⟨hs',h⟩
      change (L.step i).increase (L.site i) ≠ 0 at hp
      omega
    linarith only [he,hm,hu,hb,h0,hc,hh,ht,h₀,secondary_multiple L i hq']
end Reservations.Assembly
