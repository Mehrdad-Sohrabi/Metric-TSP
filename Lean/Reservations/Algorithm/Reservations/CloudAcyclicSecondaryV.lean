import Reservations.CloudAcyclicFundsV
import Reservations.CloudAcyclicUnusedV
import Reservations.SiteImprovement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Secondary high sites: weak incidence or a full unit of side credit. -/
noncomputable section
namespace Reservations.Assembly.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Bands.Schedules Laminar Column
open Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {C : ChildTrees D} {i : Fin L.m} {g : ℝ}

theorem second_paid (full : (L.localPlan (L.site i)).Full) (rx : RationalData x)
    (hi : highSingle L i) (hs : highSecond L i = true)
    (hm : (L.step i).increase (L.site i) = 1 → MissesSide (L.site i) (L.step i))
    (he : eligible L C i g) (sec : (L.step i).increase (L.site i) ≠ 0) :
    need L rx i + (gamma:ℝ)*g ≤ funds L i + allowance L rx i := by
  have strong := (L.localPlan _).branch_strong hx full (L.in_plan i) hs
  have paid := strong_funds sec strong hm he
  have hz := rates.2.2.2.2.2.1.trans hi.1
  cases hl : highLower L rx i with
  | true =>
    rw [need]
    linarith only [paid,hz,(margin full hi rx).1,lower_second_contact L rx i hs hl]
  | false =>
    rcases le_total (L.trial i).z 0.6 with hu|hu
    · have b := sc_le (by decide +kernel : Column.d*Column.theta ≤ 7/10)
      push_cast at b
      rw [need]
      linarith only [paid,hz,b,early_margin full hi hl hu,second_side_claim L rx i hs hl]
    have ha := (margin full hi rx).2 (by linarith only [hu])
    linarith only [paid,hu,ha,second_contact rx hs hl hu]

theorem first_weak (full : (L.localPlan (L.site i)).Full) (rx : RationalData x)
    (hi : highSingle L i) (hf : highSecond L i = false)
    (hd : (L.trial i).z < mateDifference x (L.step i)) (he : eligible L C i g)
    (sec : (L.step i).increase (L.site i) ≠ 0)
    (weak : (L.localPlan (L.site i)).sideCredit (L.step i) < 1)
    (easy : ¬(¬large L i ∧ (L.trial i).z ≤ 0.260)) :
    need L rx i + (gamma:ℝ)*g ≤ funds L i + allowance L rx i := by
  have paid := weak_funds sec weak he
  have hz := rates.2.2.2.2.2.1.trans hi.1
  have cost := first_charge rx hi hf hd
  by_cases high : 0.260 ≤ (L.trial i).z
  · linarith only [paid,hz,cost,(margin full hi rx).2 high]
  have hv : large L i := of_not_not fun h => easy ⟨h,(lt_of_not_ge high).le⟩
  have hl : highLower L rx i = true := by
    apply decide_eq_true
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num]
    linarith only [high]
  have hr := mul_le_mul_of_nonneg_right (rates.2.2.2.2.2.2.1.trans (highA_min L i hi))
    ((L.localPlan _).mateDifference_nn (L.in_plan i))
  rw [lower_margin hl]
  linarith only [cost,hr,first_unused rx hi hf hv,paid,penalty_nn L i,(low_delta hi hl).1,hz,hd]

theorem first_strong (full : (L.localPlan (L.site i)).Full) (rx : RationalData x)
    (hi : highSingle L i) (hf : highSecond L i = false)
    (hd : (L.trial i).z < mateDifference x (L.step i))
    (hm : silent L i) (he : eligible L C i g) (sec : (L.step i).increase (L.site i) ≠ 0)
    (strong : (L.localPlan (L.site i)).sideCredit (L.step i) = 1)
    (miss : large L i → (L.step i).increase (L.site i) = 1 → MissesSide (L.site i) (L.step i))
    (easy : ¬(¬large L i ∧ (L.trial i).z ≤ 0.260)) :
    need L rx i + (gamma:ℝ)*g ≤ funds L i + allowance L rx i := by
  have hz := rates.2.2.2.2.2.1.trans hi.1
  have base := sc_le (by decide +kernel : 84/100 ≤ Sites.Bplus)
  push_cast at base
  by_cases h : (L.step i).increase (L.site i) = 1 ∧ ¬ large L i
  · have high : 0.260 ≤ (L.trial i).z := le_of_not_ge fun hz => easy ⟨h.2,hz⟩
    have credit : (Sites.Bplus:ℝ) + (((L.step i).increase (L.site i):ℝ)-1)*(Column.R:ℝ) +
        1.39*((L.localPlan (L.site i)).deficit (L.step i) - (L.localPlan (L.site i)).allocated (L.step i)) +
        0.49*(L.localPlan (L.site i)).deficit (L.step i) +
        2*((theta:ℝ) - (L.trial i).b) ≤ siteY L L.sideCredit i := by
      have hh := (L.localPlan _).silent_strong hx (L.in_plan i) strong
      have hb : (L.trial i).b ≤ (theta:ℝ) := (L.selected i).eligible.2.1
      refine le_trans ?_ hh
      change _ ≤ (Sites.Bplus:ℝ) + (((L.step i).increase (L.site i):ℝ)-1)*(Column.R:ℝ) +
        1.39*((L.localPlan (L.site i)).deficit (L.step i) - (L.localPlan (L.site i)).allocated (L.step i)) +
        0.49*(L.localPlan (L.site i)).deficit (L.step i) + 3*((theta:ℝ) - (L.trial i).b)
      linarith only [hb]
    have hb : (L.trial i).b ≤ (theta:ℝ) := (L.selected i).eligible.2.1
    have ha := (margin full hi rx).2 high
    have hn := (L.localPlan _).bounded hx (L.in_plan i)
    rw [funds,componentFees,h.1,Nat.cast_one]
    rw [h.1,Nat.cast_one] at credit
    simp [penalty,h.1] at ha
    linarith only [credit,hb,hn.1,hn.2,base,ha,Paths.Global.improvement_nn L i,
      first_paid_small rx hi hf hd hm he h.2]
  have paid := strong_funds sec strong (fun h₁ => miss (of_not_not fun h₂ => h ⟨h₁,h₂⟩) h₁) he
  linarith only [paid,hz,(margin full hi rx).1,first_charge rx hi hf hd,base]

theorem secondary (full : (L.localPlan (L.site i)).Full) (rx : RationalData x)
    (hi : highSingle L i) (hd : (L.trial i).z < mateDifference x (L.step i))
    (hm : silent L i) (he : eligible L C i g) (sec : (L.step i).increase (L.site i) ≠ 0)
    (miss : highSecond L i = true ∨ large L i →
      (L.step i).increase (L.site i) = 1 → MissesSide (L.site i) (L.step i))
    (easy : highSecond L i = false → ¬(¬large L i ∧ (L.trial i).z ≤ 0.260)) :
    need L rx i + (gamma:ℝ)*g ≤ funds L i + allowance L rx i := by
  cases hf : highSecond L i with
  | true => exact second_paid full rx hi hf (miss (.inl hf)) he sec
  | false =>
    rcases ((L.localPlan _).sideCredit_bounds hx (L.in_plan i)).2.eq_or_lt with hs|hs
    · exact first_strong full rx hi hf hd hm he sec hs (fun h => miss (.inr h)) (easy hf)
    exact first_weak full rx hi hf hd he sec hs (easy hf)

end Reservations.Assembly.Mate
#print axioms Reservations.Assembly.Mate.secondary
