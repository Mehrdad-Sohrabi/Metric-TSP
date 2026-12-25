import Reservations.Funded
import Reservations.OnFlows

/-!
# Reduction to physical pools and the two kinds of wall restoration
The full rows, the primary rows and the initial supply of each ordinary
wall follow from the actual split LP and the geometry of the diagram.
-/
noncomputable section
namespace Reservations.Directed
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 3000000
section
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

structure Local (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (W : Realized L T) (H D₀ : ℝ) where
  tab : Retention.Table
  adj : Prescription D
  a : Payments
  credit : D.Region → Bands.Region.Step (n+1) → ℝ
  buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    Purchase.Offer.Diagram.OnFlows (adj.links L hc ht) tab z
  modify : Modified W hc H D₀ a.add
  comp : Direct.Rows hc (adj.links L hc ht) W (a.amounts W) credit tab

def Local.previous {hc : IsMetric c} {ht : IsKruskal (-c) K₀}
    {W : Realized L T} {H D₀ : ℝ} (a : Local hc ht W H D₀)
    (unit : lpCost c x = 1) : Funded.Local hc ht W H D₀ :=
  ⟨a.tab,a.adj,a.a,a.credit,fun z hz h => (a.buy z hz h).toLinks hc unit hz,a.modify,a.comp⟩

variable (hn : 3 ≤ n+1) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀)
    (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))

def Request : Prop :=
  let D := ProjectionBound.band c x s hs
  let L := make D hx
  let m := metricData hn hc hx unit ht
  (∀ R, (L.localPlan R).Full) →
  L.exteriorTest < (Column.margin:ℝ) →
  L.middleMass < 1/128 →
  L.directScore < (Column.margin:ℝ) →
  L.candidateFee < 0.00254 + 3*regionCost hc x (Fin.last n) s →
  SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
  ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
    totalScore W hc (m.H s) ≤ 3/2-tourOpt c + m.D s →
    Nonempty (Local hc ht W (m.H s) (m.D s))

end
/-- Remaining hypothesis for the reduction to Theorem 1.1 (`thm:main`).
It asks for local witnesses on the normalized rational instances that survive
the preceding tests. The reduction itself does not supply these witnesses. -/
def Needed : Prop :=
  ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (T : Finset (Label (n+1))) (ht : IsKruskal (-c) T),
    9956 ≤ (T.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ T, c e →
    3/2-tourOpt c < (Column.margin:ℝ) → Regional.NoLargeFamily (n+1) c x (3/2-tourOpt c) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ T, c e) →
      Request (by omega) hc hx unit ht s hs

theorem reduce (h : Needed) : Funded.Needed := by
  intro n large c x hc hx rc rx unit T ht size tight low ext g s hs event good
    full test middle direct fee site T' hT' W score
  obtain ⟨a⟩ := h large c x hc hx rc rx unit T ht size tight low ext s hs event good
    full test middle direct fee site T' hT' W score
  exact ⟨a.previous unit⟩

variable {n : ℕ} {c x : Vec n}

/-- Conditional tour bound in Theorem 1.1 (`thm:main`). This implication uses
`Needed` and leaves the deterministic polynomial-time construction separate. -/
theorem draft (h : Needed) (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    DraftTour c x := Funded.draft (reduce h) hn hc hx

/-- Conditional integrality-ratio consequence of Theorem 1.1 (`thm:main`). -/
theorem gap (h : Needed) : integralityRatio Set.univ < advertised :=
  Funded.gap (reduce h)

end Reservations.Directed
