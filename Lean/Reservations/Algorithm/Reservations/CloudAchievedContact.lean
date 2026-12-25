import Reservations.CloudAchievedJoint
import Reservations.SiteNextEndpoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Selection without a real comparison

Both price tables may be included in the list. Which one is affordable
is used in the proof only. The algorithm need not compare an integral
or a minimum to a real threshold. The two error tolerances
ε and δ cover the upper table and the sampled exterior comparison,
respectively. Their sum may be as large as the original precision.
-/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 4300000
set_option maxRecDepth 11500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {T K : Finset (Label (n+1))} (hc : IsMetric c)
  (ht : IsKruskal (-c) K) (W : Realized L T) (C : ChildTrees D)


theorem credit_at_target (L : D.Schedules hx) {ε δ : ℝ}
    (h : ε + δ ≤ (Column.precision:ℝ)) :
    L.mixedScore (HeadT1.bestSplit L) +
      (exteriorCredit L uniform + (extCost:ℝ)*δ)/(extCost:ℝ) + ε ≤
      3/2-uniform+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u := by
  have pos : 0 < (extCost:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) < extCost)
  rw [add_div,exteriorCredit,mul_div_cancel_right₀ _ pos.ne',
    mul_div_cancel_left₀ _ pos.ne',exteriorBase]
  linarith only [h]

theorem rebate_at_target (rx : RationalData x)
    {u v z cost tariff surplus : ℝ} {available : ℝ → Prop}
    (zero : available 0) (bound : cost ≤ tariff)
    (quote : ContactComparison W hc rx u v z (tariff-surplus) (cost-surplus) available) :
    ∃ r, available r ∧ cost - (Reservations.Directed.childRoom hc L +
      exteriorCredit L uniform + r + surplus) + Discount.Cutoff.earnings rx W ≤
      sharedAllowance W hc u v uniform + shiftRoom u v z := by
  by_cases h : ContactPaid W hc rx u v z (tariff-surplus)
  · refine ⟨0,zero,?_⟩
    unfold ContactPaid at h
    linarith only [h,bound]
  obtain ⟨r,hr,h'⟩ := quote h
  refine ⟨r,hr,?_⟩
  unfold ContactPaid at h'
  rw [min_eq_right (sub_le_sub bound le_rfl)] at h'
  linarith only [h']

def OfferedRebate (L : D.Schedules hx) (book : Retention.Table → Prop)
    (ε reference r : ℝ) : Prop :=
  ∃ tab, book tab ∧ headAt hc L tab (L.mixedScore (HeadT1.bestSplit L)) uniform ≤
    reference - r + (extCost:ℝ)*ε

theorem quoted_offer (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (rx : RationalData x)
    {Z : SiteRequests L} (H : Z.Selection) (E : H.plan.Placed C)
    (book : Retention.Table → Prop) (mid : Finset (Fin (C.fullPrescription K).count))
    {X : Finset C.Edge} {surplus reference tariff ε δ : ℝ}
    (disjoint : Disjoint X E.credited) (edges : ∀ a ∈ E.credited, CreditEdge C L a)
    (valid : ∀ a ∈ X, CreditEdge C L a) (extra : surplus ≤ chargedAmount C L X)
    (cap : let links := ((C.fullPrescription K).withMid mid).links L hc ht
      links.path - pathAt hc links W L.sideCredit uniform ≤
        -((R:ℝ)*L.art) - atSites L (Paths.Global.improvement L))
    (tol : ε + δ ≤ (Column.precision:ℝ))
    (sep : MiddleSeparates C L (K:=K) mid)
    (base : OfferedRebate hc L book ε reference 0)
    (bound : (∑ i, Discount.rest rx W (physicalPrice H E) i) +
        (reference + pathDebit hc ht W C uniform) ≤ tariff)
    (quote : let m := metricData hn hc hx unit ht
      ContactComparison W hc rx (m.H D.u) (m.D D.u) (m.residual D.u) (tariff-(surplus+(extCost:ℝ)*δ))
        ((∑ i, Discount.rest rx W (physicalPrice H E) i) +
          (reference + pathDebit hc ht W C uniform) - (surplus+(extCost:ℝ)*δ))
        (OfferedRebate hc L book ε reference)) :
    let links := ((C.fullPrescription K).withMid mid).links L hc ht
    ∃ tab, book tab ∧ ∃ l ∈ tab.starts, tab.rightPrice links.ledger.F
      (mergeGap c x K D.u) links.ledger.fix l < uniform := by
  obtain ⟨r,⟨tab,allowed,head⟩,bill⟩ := rebate_at_target hc W rx base bound quote
  obtain ⟨good,price⟩ := joint_price_at_target hc ht W C hn unit rx H E tab mid
    disjoint edges valid extra cap head (credit_at_target L tol) (by
      dsimp only at bill ⊢
      linarith only [bill])
  exact ⟨tab,allowed,uniform_offer hn hc unit ht W C tab _ good sep price⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.quoted_offer
