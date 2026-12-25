import Reservations.CloudCycleMediumRates
import Reservations.RegionalCreditExact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Restoration for muted mates in medium and two-small rows -/
noncomputable section
namespace Reservations.Assembly
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Grid Column Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Manuscript
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {rx : RationalData x} {C : ChildTrees D}
    {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
    {t l w a : Fin L.m → ℝ} {i : Fin L.m}
local notation "𝒵" => fundedRequests L p q t l w

theorem medium_mate_bill
    (full : ∀ R, (L.localPlan R).Full)
    (hpool : ∀ i, isMedium L i →
      (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) (p i))
    (hk : (k0:ℝ) ≤ (L.trial i).z) (hn : ¬ highSingle L i)
    (hd : (L.trial i).z < mateDifference x (L.step i)) :
    siteCharge L L.sideCredit i + memberBill L i + componentFees L i +
      (gamma:ℝ)*HeadT1.restore (Grid.excess x (L.V i)) ≤ (𝒵).ordinary i := by
  have hv := (sc_cut L i).2
  rw [endpoint_excess x (L.V i) (j := (L.trial i).right) rfl hv]
  have half := mul_le_mul_of_nonneg_left (HeadT1.restore_half hv) gamma_nn
  by_cases hz : (L.trial i).z < (fH:ℝ)
  · have hy := medium_restore L i (full _) hk hz (hpool i ⟨hk,hz⟩) hd
    have hu : (L.trial i).right ≤ 1 :=
      (le_max_right _ _).trans (sc_eligible_medium L i hz).2
    have hγ := sc_le (by decide +kernel : gamma ≤ 49/100)
    push_cast at hγ
    have he : (𝒵).pool i (smallerEnd L i) = p i := by
      simp only [fundedRequests,withLargePool,hn,false_and,ite_false,allContactPool,
        contactPool,ite_eq_right hk.not_gt,ite_true]
    have hb : p i ≤ (𝒵).total i := by
      rw [← he,total_eq]
      apply le_add_of_le_of_nonneg _ (le_max_left ..)
      have h := (smallerEnd_spec L i).1
      rcases mem_insert.mp h with h|h
      · rw [h]
        exact le_add_of_le_of_nonneg (le_max_right ..) (le_max_left ..)
      rw [mem_singleton.mp h]
      exact le_add_of_nonneg_of_le (le_max_left ..) (le_max_right ..)
    rw [SiteRequests.ordinary]
    linarith only [hy,half,hγ,mul_le_mul_of_nonneg_left hu gamma_nn,
      mul_le_mul_of_nonneg_left hb gamma_nn,mul_nonneg gamma_nn ((𝒵).inTotal_nn i)]
  have hf := le_of_not_gt hz
  have hy : largeEx L i ≤ (y:ℝ) := le_of_not_gt fun he => hn ⟨hf,he⟩
  obtain ⟨hl,hr⟩ := max_le_iff.mp hy
  linarith only [half,two_small_restore L i (full _) hf hl hr,(𝒵).ordinary_nn i]

theorem medium_mate_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hpool : ∀ i, isMedium L i →
      (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) (p i))
    (ht : HighDirections L t)
    (hk : (k0:ℝ) ≤ (L.trial i).z) (hn : ¬ highSingle L i)
    (hd : (L.trial i).z < mateDifference x (L.step i))
    (muted : H.outgoing i (L.V i) + farPortion L a i (L.V i) = 0) :
    actualPrice rx H E a i + componentFees L i +
      min ((gamma:ℝ)*HeadT1.restore (Grid.excess x (L.V i)))
        ((gamma:ℝ)*(mateDifference x (L.step i) - (L.trial i).z)) ≤
      siteMargin L (countedSiteCost L rx p q t l) i := by
  have bill := medium_mate_bill (q := q) (t := t) (l := l) (w := w) full hpool hk hn hd
  have hroot : (𝒵).rootNet i + (𝒵).ordinary i ≤ rootRestoration L i := by
    have e := no_incoming_outside L (𝒵) hk hn
    rw [headNet] at e
    rw [rootNet]
    linarith only [e,restoration_offset L i,(𝒵).rootAdd_offset i (L.U i),
      (𝒵).rootAdd_offset i (L.V i)]
  have stops : H.activeRefund a i ≤ H.stoppedRefund rx a i := by
    rw [H.activeRefund_eq,stoppedRefund]
    apply add_le_add (H.live_stopped rx a i (tested_stops L i))
    rw [liveRefund,ite_eq_left muted]
    exact H.stoppedAt_nonneg _ _ _ _
  have hpair : ¬upperPair L rx i := fun h => hn h.1
  rw [actualPrice,H.net_without_mate ha hpair,H.suppressed_net_eq ha,
    siteGain,ite_eq_right (show ¬ lowPairUsed L i from fun h => hk.not_gt h.1),
    no_high_gain rx ht hn,siteMargin]
  linarith only [bill,hroot,stops,H.fixed_nn E i,mul_nonneg gamma_nn (ha i).1,
    Paths.Global.improvement_nn L i,
    min_le_left ((gamma:ℝ)*HeadT1.restore (Grid.excess x (L.V i)))
      ((gamma:ℝ)*(mateDifference x (L.step i) - (L.trial i).z))]

end Reservations.Assembly
#print axioms Reservations.Assembly.medium_mate_price
