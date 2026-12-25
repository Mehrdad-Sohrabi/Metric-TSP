import Reservations.SiteCountInput
import Reservations.SitePairedPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reimbursing Δ over the entire lower high range (§12, pair:lower) -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x) {a l w : Fin L.m → ℝ}

theorem count_reserve (full : ∀ R, (L.localPlan R).Full)
    (hl : CountDirections L rx l) {i : Fin L.m} (hi : highSingle L i) :
    0 ≤ highReserve L rx i (l i) ∧ 0 ≤ highExteriorExtra L i := by
  obtain ⟨_,_,hs,he⟩ := high_funding L rx full (baseLarge_spec L rx hl) i hi
  refine ⟨?_,he⟩
  rw [highReserve,largeClaim]
  split
  next hu => exact sub_nonneg.mpr ((hl i).1 (.inl hu)).2
  have hn : 0 ≤ l i := by
    by_cases h : countLarge L rx i
    · rcases ((hl i).1 h).1 with h|⟨_,_,_,_,hh,_⟩
      · exact h.1.ge
      exact hh.le
    exact ((hl i).2 h).ge
  rw [sub_zero]
  exact add_nonneg hs (mul_nonneg gamma_nn hn)

theorem second_count_complete (full : ∀ R, (L.localPlan R).Full)
    (ha : FarDirections L a) (hw : WitnessDirections L w) (hp : SecondaryPaid L rx w)
    {i : Fin L.m} (hi : highSingle L i) (hz : (L.trial i).z ≤ 0.260)
    (hs : highSecond L i = true) (h2 : ¬2 ≤ (L.step i).increase (L.site i)) :
    contactGap L rx i (w i) + highImprovement L rx i ≤
      secondSurplus L i + (gamma:ℝ)*a i := by
  have ht := (through_upper L rx i hi (by linarith only [hz])).1
  have hlow := count_lower L rx hz
  have h0 : (L.step i).increase (L.site i) ≠ 0 := by
    intro he
    have hb := (L.localPlan _).branch_strong hx (full _) (L.in_plan i) hs
    have ha := (L.localPlan _).sideCredit_primary hx (L.in_plan i) he
    exact zero_ne_one (ha.symm.trans hb)
  have h1 : (L.step i).increase (L.site i) = 1 := by omega
  by_cases hm : MissesSide (L.site i) (L.step i)
  · have hv := second_missed_count L rx hw full h1 hs hlow hm
    linarith only [hv,ht,secondSurplus_nn L i,mul_nonneg gamma_nn (ha i).1]
  have hk := second_small_assigned L (full _) hi hz ⟨hs,h1,hm⟩
  rw [secondSurplus,ite_eq_left ⟨hi,hz,hs,hk⟩]
  linarith only [ht,every_lower_contact L rx ha hw hp full hi hlow]

theorem lower_count_complete (full : ∀ R, (L.localPlan R).Full)
    (ha : FarDirections L a) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (hp : SecondaryPaid L rx w)
    {i : Fin L.m} (hi : highSingle L i) (hu : highLower L rx i = true) :
    contactGap L rx i (w i) + highImprovement L rx i - highReserve L rx i (l i) -
      highExteriorExtra L i - assignedSurplus L rx i - secondSurplus L i -
      (gamma:ℝ)*a i + multiTail L i ≤ 0 := by
  have hz : (L.trial i).z ≤ 0.61 := by
    have hh := Grid.sc_le (of_decide_eq_true hu : exactRate L rx i ≤ 0.5)
    rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num] at hh
    linarith only [hh]
  have hc := assignedSurplus_nn L rx i
  have hs := secondSurplus_nn L i
  obtain ⟨hb,he⟩ := count_reserve L rx full hl hi
  rw [multiTail]
  by_cases h2 : 2 ≤ (L.step i).increase (L.site i)
  · rw [ite_eq_left h2]
    linarith only [hc,hs,hb,he,mul_nonneg gamma_nn (ha i).1,multi_lower_gap L rx hw full i hi hz h2]
  rw [ite_eq_right h2]
  rcases le_total 0.260 (L.trial i).z with ht|ht
  · have hn := (through_upper L rx i hi hz).2 (.inl ht)
    linarith only [hn,hc,hs,hb,he,every_lower_contact L rx ha hw hp full hi hu]
  cases hh : highSecond L i with
  | true =>
    linarith only [hb,he,hc,second_count_complete L rx full ha hw hp hi ht hh h2]
  | false =>
    have h : countFirst L i := ⟨hi,ht,hh,h2⟩
    by_cases live : mateDifference x (L.step i) ≤ (L.trial i).z ∨ largerEnd L i = (L.step i).U
    · have hh := count_first_funds L rx ha hw full h ((hl i).1 (.inr ⟨h,live⟩)).1
      linarith only [hs,hh,countTail_nonneg L rx full i]
    obtain ⟨hd,hu⟩ := not_or.mp live
    have hu' : smallerEnd L i = (L.step i).U := by
      unfold largerEnd at hu
      unfold smallerEnd
      split
      · rfl
      next h => exact (hu (ite_eq_right h)).elim
    have he := (hl i).2 (fun hh => hh.elim (fun u => hd u.2.2.2.2.2)
      (fun u => u.2.elim hd hu))
    rw [he]
    linarith only [hs,count_without_large L rx ha hw h (lt_of_not_ge hd) hu']

def countCorrection (i : Fin L.m) (l w : ℝ) :=
  if highLower L rx i then 0 else highCorrection L rx i l w - highExteriorExtra L i

theorem count_adjusted_gap (full : ∀ R, (L.localPlan R).Full)
    (ha : FarDirections L a) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (hp : SecondaryPaid L rx w)
    {i : Fin L.m} (hi : highSingle L i) (hn : ¬upperPair L rx i) :
    contactGap L rx i (w i) + highImprovement L rx i - highReserve L rx i (l i) -
      highExteriorExtra L i - assignedSurplus L rx i - secondSurplus L i -
      (gamma:ℝ)*a i + multiTail L i ≤ countCorrection L rx i (l i) (w i) := by
  rw [countCorrection]
  split
  next hu => exact lower_count_complete L rx full ha hl hw hp hi hu
  next hu =>
    have hh : ¬countFirst L i := fun h => hu (count_lower L rx h.2.1)
    have he := adjusted_gap L rx full ha (baseLarge_spec L rx hl) hw hp hi hn
    rw [baseLarge_eq L rx hl hh] at he
    linarith only [he,assignedSurplus_nn L rx i,secondSurplus_nn L i]

end Reservations.Assembly
