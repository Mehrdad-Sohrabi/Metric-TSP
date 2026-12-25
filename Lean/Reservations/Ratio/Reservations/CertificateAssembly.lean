import Reservations.EndpointTariff
import Reservations.FourP1
import Reservations.PaperAssembly

/-!
# Assembly from the ordered scalar matrix inequalities

The dense singleton comparison in Section 5.4 reduces to the positive
table endpoints in `Exterior.PanelChart.Endpoints`. The table and affine
interpolation are proved in `EndpointChart` and `EndpointCover`. The
remaining scalar inequalities range over all admissible shifted binomial
laws. A finite mesh check still needs a soundness and coverage proof.

This file also isolates the signed projection, threshold need and priced
payment. None of these obligations is asserted unconditionally.
-/
noncomputable section

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

theorem testBinAll_of_endpoints (h : Exterior.PanelChart.Endpoints)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) : H.TestBinAll ν := by
  intro R hR _ hp
  obtain ⟨he,hne,hE,hlt⟩ := scheduled_P R hR
  have hD : Stage.castShore (rootFree R.P) ∈ d.nodes := he.symm ▸ node_region R
  rw [hE]
  exact Stage.testBin_of_endpoints H.regionList hx ν h hν hD hne hlt hp

theorem needed_of_testBinOnly (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h : H.TestBinAll ν) : H.NeededTest ν :=
  H.needed_of_trials ν hν (H.trialInputsAll_of_testBin ν hν
    (H.fourLayerAll_of_pairLaws ν hν (H.pairLawsAll_of_two ν hν (H.pairTwoAll_proved ν hν))) h)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Exterior
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- This stronger sufficient hypothesis uses the ramp estimate even for
flat table entries. The ordinary 21-entry calculation does not justify it. -/
theorem neededTestOpen_of_cert {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧ L.TestCertAll ν) :
    NeededTestOpen L := by
  obtain ⟨ν,hν,cert⟩ := h
  exact ⟨ν,hν,L.needed_of_testBinOnly ν hν (L.testBinAll_of_cert ν hν cert)⟩

/-- The exact flat-table alternative. Existence of a max-entropy limit and
all graph and spectral inputs follow from the subtour point. -/
theorem neededTestOpen_of_endpoints (h : Exterior.PanelChart.Endpoints) (hn : 2 ≤ n)
    (L : D.Schedules hx) : NeededTestOpen L := by
  obtain ⟨ν₀⟩ := exists_treeDist_of_inTreePolytope hn (Exterior.Trees.internal_polytope hx)
  obtain ⟨ν,hν⟩ := exists_maxEntropyLimit hn ν₀
  exact ⟨ν,hν,L.needed_of_testBinOnly ν hν (L.testBinAll_of_endpoints h ν hν)⟩

end Exterior

/-- One common system of child trees and one retention table with
the threshold need and the priced payment on every remaining instance.
This obligation contains no dense matrix or tree-distribution hypothesis. -/
def JointPaymentOpen : Prop :=
  ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (K₀ : Finset (Label (n+1))) (ht : IsKruskal (-c) K₀),
    9956 ≤ (K₀.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e →
    3/2-tourOpt c < (Column.margin:ℝ) → Regional.NoLargeFamily (n+1) c x (3/2-tourOpt c) →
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
        totalScore W hc (m.H s) ≤ 3/2-tourOpt c + m.D s →
        ∃ (C : ChildTrees D) (tab : Retention.Table),
          PaperNeedOpen hc hx C ht (by omega) tab ∧
            PricedPaidOpen hc ht W C tab (m.H s) (m.D s)

theorem final_of_endpoints (h : Exterior.PanelChart.Endpoints) (pay : JointPaymentOpen) :
    PaperFinalOpen := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  exact ⟨neededTestOpen_of_endpoints h (by omega) L,
    pay large c x hc hx rc rx unit K₀ ht size tight low ext s hs event good
      full test middle direct fee site T hT W score⟩

/-- Tour conclusion of Theorem 1.1 under the three remaining obligations. -/
theorem draft_of_endpoints (panels : Exterior.PanelChart.Endpoints)
    (signed : PaperSignedOpen) (pay : JointPaymentOpen) {n : ℕ} {c x : Vec n}
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  draft_of_final signed (final_of_endpoints panels pay) hn hc hx

/-- Integrality ratio consequence, under exactly the same obligations. -/
theorem gap_of_endpoints (panels : Exterior.PanelChart.Endpoints)
    (signed : PaperSignedOpen) (pay : JointPaymentOpen) :
    integralityRatio Set.univ < advertised :=
  gap_of_final signed (final_of_endpoints panels pay)

end Reservations.Assembly
