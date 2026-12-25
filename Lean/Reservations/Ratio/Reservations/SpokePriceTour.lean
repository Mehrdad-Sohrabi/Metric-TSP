import Reservations.SpokeCoreTour
import Reservations.SpokeEdited

/-!
# One tour inequality across all selected levels

The remaining items are the physical completion edges, the ordinary
reservation savings gained or lost at completion, and the spoke bonus.
No bound on the total new tree price or on an additional deficit is
an input to this statement.
-/

noncomputable section
namespace Reservations.Bands.Schedules.ContactFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
open Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2200000
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {K₀ T : Labels n}
    {Q : Plan n m} {E : Interleaved Q k} (F : ContactFamily P T)

abbrev Index := Σ j : ↥F.levels, ↥(F.pieces j)

def units (e : Fin k ≃ F.Index) (i : Fin k) := floorPrice d (e i).1
def widthsAt (e : Fin k ≃ F.Index) (i : Fin k) := F.h (e i).1

/-- Exactly which whole child was chosen for each scheduled piece. -/
def Matches (D : MultilevelSchedule E) (e : Fin k ≃ F.Index) :=
  ∀ i, E.A (D.atTest i) = F.child (e i).1 (e i).2 ∧
    E.B (D.atTest i) = F.rest (e i).1 (e i).2

def correction := ∑ j ∈ F.levels, ∑ K ∈ F.pieces j,
  floorPrice d j * (F.h j/2 * (cutSum x (F.rest j K) - cutSum x K) - 1)

theorem correction_eq (D : MultilevelSchedule E) (e : Fin k ≃ F.Index)
    (agree : F.Matches D e) :
    treeCorrection E x D.atTest (F.units e) (F.widthsAt e) = F.correction := by
  let p (j : ℤ) (K : Piece n) :=
    floorPrice d j * (F.h j/2 * (cutSum x (F.rest j K) - cutSum x K) - 1)
  let q (r : F.Index) := p r.1 r.2
  calc treeCorrection E x D.atTest (F.units e) (F.widthsAt e)
      = ∑ i, q (e i) := by
        refine sum_congr rfl fun i _ => ?_
        obtain ⟨a,b⟩ := agree i
        have sub := (F.valid _ (e i).1.property _ (e i).2.property).2.1
        rw [SwitchesSeq.seqRise,a,b,rest,union_sdiff_of_subset sub]
        rfl
    _ = ∑ r, q r := Equiv.sum_comp e q
    _ = F.correction := by
      rw [Fintype.sum_sigma]
      unfold correction
      rw [← sum_coe_sort F.levels (fun j => ∑ K ∈ F.pieces j, p j K)]
      exact sum_congr rfl fun j _ => sum_coe_sort (F.pieces j) (p j)

/-- The net improvement from completion, before the numerical bounds
on omitted edges and represented-site losses. The multiset equation
in `tour` allows cancellations when the parties share labels. -/
def improvement (W : Realized P T) (Q : Plan n m)
    (e : Fin k ≃ F.Index) (s : Fin k → ℝ) (added omitted : Edges n) :=
  cost (clipped d) omitted - cost (clipped d) added +
    (ordinarySavings Q x (clipped d) - ordinarySavings W.plan x (clipped d)) +
    switchBonus (F.units e) (F.widthsAt e) s

/-- Simultaneous multilevel price bound for a completed ordinary and
spoke plan. The literal multiset equality leaves the user free to
account for the new and omitted labels in the order of completion. -/
theorem tour (W : Realized P T)
    (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K₀) (hT : Greedy P.priorityKey T) :
    ∃ Y : ℤ → Piece n → Labels n,
      (∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Y j K)) ∧
      ∀ {m k : ℕ} {Q : Plan n m} {E : Interleaved Q k} (D : MultilevelSchedule E)
        (e : Fin k ≃ F.Index) (s : Fin k → ℝ) (added omitted : Edges n),
        F.Matches D e → (∀ i, D.Budget x (clipped d) i (F.units e i) (F.widthsAt e i) (s i)) →
        D.Restoration → beforeRepairs E + omitted = F.edited Y + added →
        TourAt c (3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
          (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
          (∑ i, W.gain i) - W.bonus - F.improvement W Q e s added omitted) := by
  obtain ⟨Y,hY,hprice⟩ := F.edited_budget W hn hc unit hK hT
  refine ⟨Y,hY,?_⟩
  intro m k Q E D e s added omitted agree budget restore complete
  have t := D.core_tour hn hc hx (clipped d) (fun _ => d.adjusted_ge _)
    (F.units e) (F.widthsAt e) s budget restore
  rw [unit,F.correction_eq D e agree] at t
  have diff := congrArg (cost (clipped d)) complete
  rw [cost_add,cost_add] at diff
  apply t.mono
  unfold improvement ordinarySavings
  unfold ordinarySavings correction at *
  linarith only [diff,hprice]

end Reservations.Bands.Schedules.ContactFamily
