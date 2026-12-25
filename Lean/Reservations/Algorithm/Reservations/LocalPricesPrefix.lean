import Reservations.OpenEquivalence
import Reservations.SpokePayment
import Reservations.MatrixRatio

/-!
# A sufficient local target without the unknown optimum in its hypotheses

Use the working margin itself as the cap on the two kinds of regional
families and on the residual score. Ask for the concrete spoke data, two
other tour witnesses and the scalar comparison for the same data as
the signed and retention tests. This is a sufficient strengthening.
It does not assume that a counterexample to the claimed ratio exists.
It remains to produce these data, even if all exterior checks succeed.
-/
noncomputable section
namespace Reservations.Review
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 2000000

section Witness
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}
    (hc : IsMetric c) (links : CommonLinks L K₀) (W : Realized L T)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)

def pathAt (β : ℝ) : ℝ :=
    (Collection.invV:ℝ)*(3/2-β) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*(links.ledger.midLoss)
    + (d:ℝ)*(L.missing) - (R:ℝ)*(L.counts (Fin.last n) credit) + (cQ:ℝ)*(L.QO + L.QX)
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c (Fin.last n))
    + atSites L (pathCharge W) + bill hc D.u L.removals (fun U => Child.path (Grid.excess x U))

def headAt (L : D.Schedules hx) (tab : Retention.Table) (q β : ℝ) : ℝ :=
    (gamma:ℝ)*(tab.average) + ((cQ:ℝ)*L.candidateFee - (extCost:ℝ)*q) -
    ((mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c (Fin.last n)) +
      (poleCost:ℝ)*(3/2-β+precision) +
      (Ggap:ℝ)*skippedExcess hc x D.u +
      bill hc D.u L.removals (fun U => Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)))

theorem path_bound {β σ : ℝ} (w : TourAt c β)
    (bound : links.path ≤ pathAt hc links W credit β + σ) :
    PathRowOpen hc links W credit σ := by
  have nn := (Rat.cast_nonneg (K := ℝ)).mpr (by decide +kernel : 0 ≤ Collection.invV)
  have low := mul_le_mul_of_nonneg_left (sub_le_sub_left (tourOpt_le hc w) (3/2)) nn
  unfold PathRowOpen pathAllowance
  unfold pathAt at bound
  linarith only [low,bound]

theorem head_bound (L : D.Schedules hx) (tab : Retention.Table) {β τ : ℝ}
    (w : TourAt c β) (bound : headAt hc L tab L.plainScore β ≤ τ) :
    HeadRowOpen hc tab L L.plainScore τ := by
  have nn := (Rat.cast_nonneg (K := ℝ)).mpr (by decide +kernel : 0 ≤ poleCost)
  have low := mul_le_mul_of_nonneg_left (sub_le_sub_left (tourOpt_le hc w) (3/2)) nn
  unfold HeadRowOpen PricedHead.headBillAt
  unfold headAt at bound
  linarith only [low,bound]
end Witness

def Accounting : Prop :=
  ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (K₀ : Finset (Label (n+1))) (ht : IsKruskal (-c) K₀),
    9956 ≤ (K₀.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e →
    Regional.NoLargeFamily (n+1) c x (Column.margin:ℝ) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e) →
      let D := ProjectionBound.band c x s hs
      let L := make D hx
      let m := metricData (by omega) hc hx unit ht
      (∀ R, (L.localPlan R).Full) →
      L.exteriorTest < (Column.margin:ℝ) →
      L.middleMass < 1/128 →
      L.directScore < (Column.margin:ℝ) →
      L.candidateFee < 0.00254 + 3*regionCost hc x (Fin.last n) s →
      SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
      ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
        totalScore W hc (m.H s) < (Column.margin:ℝ) + m.D s →
        ∃ (C : ChildTrees D) (tab : Retention.Table),
          LocalSigned hc hx C ht (by omega) tab ∧
          PaperNeedOpen hc hx C ht (by omega) tab ∧
          ∃ (B : SpokeInputs W) (β Bs Bl σ τ : ℝ), TourAt c β ∧ TourAt c Bs ∧ TourAt c Bl ∧
            ((C.fullPrescription K₀).links L hc ht).path ≤
              pathAt hc ((C.fullPrescription K₀).links L hc ht) W (fun _ _ => 0) β + σ ∧
            headAt hc L tab L.plainScore β ≤ τ ∧
            pairCharges hc L (fun _ _ => 0) + σ + τ ≤ allowanceTotal W (guaranteed W hc) +
              13.51*tourGain hc W (m.H s) (m.D s) Bs +
              1.04*tourGain hc W (m.H s) (m.D s) Bl + 2.70*B.gain hc

end Reservations.Review
