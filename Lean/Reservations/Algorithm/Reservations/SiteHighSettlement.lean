import Reservations.SiteHeadDemand
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Physical high-site settlement, separating the exceptional contacts (§12) -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def contactGap (i : Fin L.m) (w : ℝ) :=
  residualContact L rx i + highOutstanding L rx i - highSurplus L rx i - (gamma:ℝ)*w

def residualHigh (i : Fin L.m) (l w : ℝ) :=
  contactGap L rx i w + highImprovement L rx i - componentFees L i -
    highReserve L rx i l - highExteriorExtra L i - 0.000000200

theorem small_price_nn (i : Fin L.m) : 0 ≤ (Sites.T:ℝ)*smallEx L i :=
  mul_nonneg (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.T)) (high_small_nn L i)

theorem witness_nn {w : Fin L.m → ℝ} (hw : WitnessDirections L w) (i : Fin L.m) :
    0 ≤ w i := by
  rcases (hw i).1 with h
  by_cases hh : firstSecondary L i ∧ (L.localPlan (L.site i)).needsWitness (L.step i)
  · rcases (h hh).1 with h|⟨_,_,_,_,_,_,_,_,hp,_⟩
    · exact h.1.ge
    exact hp.le
  exact ((hw i).2 hh).ge

theorem contact_direct {w : Fin L.m → ℝ} (hw : WitnessDirections L w)
    (hp : SecondaryPaid L rx w) {i : Fin L.m} (hi : highSingle L i)
    (hf : highSecond L i = false)
    (hd : (L.step i).increase (L.site i) ≠ 0 ∨
      (L.localPlan (L.site i)).D ≤ 0 ∨
        ((L.trial i).z < mateDifference x (L.step i) ∧ highCount L i ≠ 0)) :
    contactGap L rx i (w i) ≤ 0 := by
  have ho : highOutstanding L rx i = 0 := by simp [highOutstanding,highAdditional,hf]
  have hn : ¬ usesLarge L rx i := by
    rintro ⟨_,_,_,he,hD,hm⟩
    rcases hd with h|h|h
    · exact h he
    · exact h.not_gt hD
    exact h.1.not_ge hm
  have hg := mul_nonneg gamma_nn (witness_nn L hw i)
  rw [contactGap,ho,residualContact]
  by_cases hz : highCount L i = 0
  · rw [ite_eq_left hz,largeClaim,ite_eq_right hn]
    by_cases h0 : (L.step i).increase (L.site i) = 0
    · have hh := (first_direct_paid L rx i hi hf h0).1
        ((hd.resolve_left (not_not.mpr h0)).resolve_right (fun h => h.2 hz))
      linarith only [hh,hg,small_price_nn L i]
    have hh := (hp i ⟨hi,hf,h0⟩).1
    linarith only [hh,small_price_nn L i]
  rw [ite_eq_right hz,ite_eq_right hn]
  by_cases h0 : (L.step i).increase (L.site i) = 0
  · have hh := (first_direct_paid L rx i hi hf h0).2
      ((hd.resolve_left (not_not.mpr h0)).imp_right And.left)
    linarith only [hh,hg,upperExtra_bound L rx i]
  have hh := (hp i ⟨hi,hf,h0⟩).2
  linarith only [hh,upperExtra_bound L rx i]

theorem contact_lower {w : Fin L.m → ℝ} (hw : WitnessDirections L w)
    (hp : SecondaryPaid L rx w) (hf : ∀ R, (L.localPlan R).Full)
    {i : Fin L.m} (hi : highSingle L i) (hl : highLower L rx i = true)
    (hk : highCount L i ≠ 0 ∨ highSecond L i = true) :
    contactGap L rx i (w i) ≤ 0 := by
  have hg := mul_nonneg gamma_nn (witness_nn L hw i)
  have hs := highSurplus_nn L rx i (hf _)
  have ho : highOutstanding L rx i = 0 := by simp [highOutstanding,highAdditional,hl]
  by_cases h2 : highSecond L i = true
  · have ha : highAssignedExtra L rx i = 0 := by
      simp [highAssignedExtra,Sites.High.assignedExtra,h2,hl]
    have hz : highZeroExtra L rx i = 0 := by
      simp [highZeroExtra,Sites.High.zeroExtra,h2,hl]
    have hn : ¬ usesLarge L rx i := fun h => Bool.false_ne_true (h.2.2.1.symm.trans h2)
    have he : upperExtra L rx i = 0 := by simp [upperExtra,h2]
    rw [contactGap,ho,residualContact]
    simp only [ite_eq_right hn,ha,hz,he,largeClaim]
    split <;> linarith only [hs,hg,small_price_nn L i]
  have hk' := hk.resolve_right h2
  have hb := Bool.eq_false_iff.mpr h2
  by_cases hu : usesLarge L rx i
  · rw [contactGap,ho,residualContact,ite_eq_right hk',ite_eq_left hu]
    linarith only [hs,hg]
  refine contact_direct L rx hw hp hi hb ?_
  by_cases hc : (L.step i).increase (L.site i) = 0
  · refine .inr (or_iff_not_imp_left.mpr fun hD => ?_)
    exact ⟨lt_of_not_ge fun hm => hu ⟨hi,hl,hb,hc,not_le.mp hD,hm⟩,hk'⟩
  exact .inl hc

variable {L rx} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {C : ChildTrees D}

theorem high_settlement (rx : RationalData x) (H : (fundedRequests L p q t l w).Selection)
    (E : H.plan.Placed C) (ht : HighDirections L t) {i : Fin L.m} (hi : highSingle L i) :
    lowerNetSiteCost L rx p q t l i ≤
      (fundedRequests L p q t l w).ordinary i + H.fixed E i +
        headAtU L i (t i) + residualHigh L rx i (l i) (w i) := by
  have ha := high_ordinary H E ht hi
  have hd := lower_demand L rx i ((ht i).1 hi)
  rw [lowerNetSiteCost,ite_eq_left hi,lowerHighRow,residualHigh,contactGap]
  linarith only [ha,hd]

end Reservations.Assembly
