import Reservations.Directed
import Reservations.TreeOffers

/-!
# Exact attachment bill in the directed reduction

Charging the path and head rows at equality leaves one numerical
bill. Moving a shared amount between those two rows does not
change that bill. The spoke credit is included once.
-/
noncomputable section
namespace Reservations.Directed
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 2500000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}
    (hc : IsMetric c) (links : CommonLinks L K₀) (W : Realized L T)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ) (tab : Retention.Table)

def pathRoom :=
    (Collection.invV:ℝ)*(3/2-tourOpt c) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*(links.ledger.midLoss)
    + (d:ℝ)*(L.missing) - (R:ℝ)*(L.counts (Fin.last n) credit) + (cQ:ℝ)*(L.QO + L.QX)
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c (Fin.last n))
    + atSites L (pathCharge W) + bill hc D.u L.removals (fun U => Child.path (Grid.excess x U))
    - links.path

def headBill (L : D.Schedules hx) (tab : Retention.Table) :=
    (gamma:ℝ)*(tab.average) + L.directDebit -
    ((mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c (Fin.last n)) +
      (poleCost:ℝ)*(3/2-tourOpt c+precision) +
      (Ggap:ℝ)*skippedExcess hc x D.u +
      bill hc D.u L.removals (fun U => Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)))

def childRoom (L : D.Schedules hx) :=
  bill hc D.u L.removals (fun U => Child.spoke (Grid.excess x U))

def attachmentBill :=
  (cQ:ℝ)*L.tauBill + headBill hc L tab - atSites L (allowance L) -
   supply L (Fin.last n) credit - pathRoom hc links W credit - childRoom hc L

def exactTotals (amount : ℝ) : Direct.Totals :=
  ⟨0,headBill hc L tab,pathRoom hc links W credit,amount⟩

theorem exact_rows {amount : ℝ} (paid : attachmentBill hc links W credit tab ≤ amount) :
    Direct.Rows hc links W (exactTotals hc links W credit tab amount) credit tab := by
  constructor
  · dsimp only [exactTotals,Direct.Totals.charges,Direct.Totals.priced,Effective.Summary.charges,
      pathRoom]
    exact le_of_eq (by ring)
  · dsimp only [exactTotals,Direct.Totals.charges,Direct.Totals.priced,Effective.Summary.charges,
      headBill]
    exact le_of_eq (by ring)
  · dsimp only [exactTotals,Direct.Totals.charges,Direct.Totals.priced,Effective.Summary.charges]
    unfold attachmentBill childRoom at paid
    linarith only [paid]

theorem exact_limit {a : Direct.Totals} (r : Direct.Rows hc links W a credit tab) :
    attachmentBill hc links W credit tab ≤ a.pairSaving := by
  obtain ⟨h₁,h₂,h₃⟩ := r
  dsimp only [Direct.Totals.charges,Direct.Totals.priced,Effective.Summary.charges] at h₁ h₂ h₃
  unfold attachmentBill childRoom pathRoom headBill
  linear_combination h₁ + h₂ + h₃

theorem exact_iff (amount : ℝ) :
    (∃ a : Direct.Totals, a.pairSaving = amount ∧ Direct.Rows hc links W a credit tab) ↔
    attachmentBill hc links W credit tab ≤ amount := by
  constructor
  · rintro ⟨a,rfl,ha⟩
    exact exact_limit _ _ _ _ _ ha
  exact fun paid => ⟨_,rfl,exact_rows _ _ _ _ _ paid⟩

end Reservations.Directed
