import Reservations.SiteConnectorClass
import Reservations.SiteStoppedPair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Pair price after stopping, assignment premium upgrades and the incidence payment
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {a : Fin L.m → ℝ}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))}
local notation "𝒵" => fundedRequests L p q t l w

theorem actual_low_pair (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) {i : Fin L.m} (hi : lowPairUsed L i) :
    actualPrice rx H E a i + H.fixed E i + savingPair L i ≤
      afterAssigned L rx i + 2*(Sites.chosen (exactRate L rx i):ℝ) := by
  have hn : ¬upperPair L rx i := fun h => hi.1.not_ge (Incidence.paperPolicy.ordered'.trans h.1.1)
  have h₁ := stopped_pending H ha full hq hi
  have h₂ := low_open_fixed (p := p) (t := t) (l := l) (w := w) hq hi.1
  have hs : (L.localPlan (L.site i)).hasLow (L.step i) (smallerEnd L i) = true := hi.2.2.1
  have hb : (L.localPlan (L.site i)).hasLow (L.step i) (largerEnd L i) = true := hi.2.2.2
  have h₃ := ends_permute L i (lowFixed L rx i)
  have hh₁ : lowFixed L rx i (smallerEnd L i) = (Sites.chosen (exactRate L rx i):ℝ) := by
    rw [lowFixed,ite_eq_left hs]
  have hh₂ : lowFixed L rx i (largerEnd L i) = (Sites.chosen (exactRate L rx i):ℝ) := by
    rw [lowFixed,ite_eq_left hb]
  rw [hh₁,hh₂] at h₃
  rw [actualPrice,siteGain,ite_eq_left hi,H.net_without_mate ha hn,Selection.suppressedNet,
    far_split,countedSiteCost,afterAssigned]
  rw [residualLow] at h₂
  linarith only [h₁,h₂,h₃,mul_nonneg gamma_nn (ha i).1,
    assignedSurplus_nn L rx i,secondSurplus_nn L i]

theorem savingPair_nonneg (L : D.Schedules hx) (i : Fin L.m) : 0 ≤ savingPair L i := by
  have hn {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) : 0 ≤ stopSaving L U := by
    rw [stopSaving]
    split
    · rw [HeadPole.child_excess_eq (L.site i) (L.removal_parent i hu)]
      exact div_nonneg (mul_nonneg gamma_nn ((L.site i).child_excess hx
        (L.removal_parent i hu))) (by norm_num)
    exact le_rfl
  exact add_nonneg (hn (smallerEnd_spec L i).1) (hn (largerEnd_spec L i).1)

theorem savingPair_large (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m)
    (h : L.outsideW i ≤ 0.05) (hl : 0.23 ≤ largeEx L i) :
    selectedColumn L rx i - savingPair L i ≤ 0.0185 := by
  have he : mateDifference x (L.step i) ≤ (L.trial i).z := by
    rw [outsideW_eq] at h
    have hf : 0.05 ≤ (L.trial i).z :=
      le_trans (by norm_num [f] : (0.05:ℝ) ≤ f) (L.valid i).2.2.2
    linarith only [hf,h,(L.valid i).2.1]
  have hs : 0.23 ≤ exactLarge L rx i := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactLarge_cast,show ((0.23:ℚ):ℝ) = 0.23 by norm_num]
    exact hl
  have hb : selectedColumn L rx i ≤ 0.07425 := by
    rw [selectedColumn,Sites.assigned,Sites.assigned,ite_eq_right hs.not_gt]
    split <;> norm_num
  have hg := Grid.sc_le (by decide +kernel : 5575/100000 ≤ gamma*(23/100)/2)
  push_cast at hg
  rw [savingPair,stopSaving,stopSaving,ite_eq_left (both_stop L i he (smallerEnd_spec L i).1),
    ite_eq_left (both_stop L i he (largerEnd_spec L i).1),
    endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i),
    endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)]
  linarith only [hb,hg,mul_le_mul_of_nonneg_left hl gamma_nn,
    mul_nonneg gamma_nn (high_small_nn L i)]

def connectorDue (L : D.Schedules hx) (i : Fin L.m) :=
  if connectorClass L i then 0.073 - connectorFund L i else 0

theorem column_reduction (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m)
    (hi : lowPairUsed L i) (hn : ¬lowDirect L i) :
    selectedColumn L rx i - savingPair L i - 0.0185 +
      (Sites.σ:ℝ)*(L.trial i).b - siteY L L.sideCredit i ≤ connectorDue L i := by
  have hb := selectedColumn_upper L rx i
  have hs := savingPair_nonneg L i
  obtain ⟨hf,hw⟩ := connector_earnings L hn
  rw [connectorDue]
  split
  · linarith only [hb,hs,hf]
  next hc =>
    by_cases ho : 0.05 ≤ L.outsideW i
    · linarith only [hb,hs,hw,ho]
    have hp := (direct_off L hn).1
    have h0 : 0 ≤ connectorFund L i := by
      have hh := (L.localPlan _).bounded hx (L.in_plan i)
      linarith only [connector_lower L i hp,hh.1,hh.2]
    by_cases hl : 0.23 ≤ largeEx L i
    · linarith only [h0,hf,savingPair_large L rx i (le_of_not_ge ho) hl]
    have hD : 0.073 ≤ connectorFund L i := by
      apply connector_paid L i hp
      by_contra h
      apply hc
      exact ⟨hi,hn,lt_of_not_ge (fun h₁ => h (.inl h₁)),
        fun he => lt_of_not_ge (fun h₁ => h (.inr ⟨he,h₁⟩)),
        (lt_of_not_ge ho).trans (by norm_num),lt_of_not_ge hl,.inl (le_of_not_ge ho)⟩
    linarith only [hb,hs,hf,hD]

theorem connector_reduction (L : D.Schedules hx) (rx : RationalData x)
    (full : ∀ R, (L.localPlan R).Full) {i : Fin L.m} (hi : lowPairUsed L i)
    (hn : ¬lowDirect L i) :
    afterAssigned L rx i + 2*(Sites.chosen (exactRate L rx i):ℝ) - savingPair L i -
      (2*(Sites.σ:ℝ) - 0.0002) ≤ connectorDue L i := by
  have hp := (direct_off L hn).1
  have hg := low_margin_bound L rx i
  have hs := (L.localPlan _).primary_no_surcharge hx (full _) (L.in_plan i) hi.1 hp
  rw [afterAssigned,hs]
  linarith only [column_reduction L rx i hi hn,upgrade_gain L rx i,hg,
    (L.valid i).2.2.2,Paths.Global.improvement_nn L i]
end Reservations.Assembly
