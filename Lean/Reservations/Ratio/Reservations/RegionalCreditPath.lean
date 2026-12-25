import Reservations.PathMiddleExtension
import Reservations.JointPayment
import Reservations.ShiftWeight
import Reservations.ExteriorLedger
import Reservations.RegionalChoice

/-! Keep the best known tour bound when charging a prescribed set of links.
Marking any of those links as middle can only decrease the charge. -/
noncomputable section
namespace Reservations.Manuscript
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {T K : Labels (n+1)}
    (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (W : Realized L T)

def guaranteedSaving (exterior : ℝ) :=
  let m := metricData (by omega) hc hx unit ht
  max exterior <| max (1 - ∑ e ∈ K, c e) <|
    max L.directScore <| max L.exteriorTest <| max (0.0129 * L.middleMass) <|
      max (SiteTest.floorTotal L - (SiteTest.rate * m.H D.u + m.D D.u))
        (totalScore W hc (m.H D.u) - m.D D.u)

theorem guaranteedSaving_le {exterior : ℝ} (h : exterior ≤ 3/2 - tourOpt c) :
    guaranteedSaving hn hc unit ht W exterior ≤ 3/2 - tourOpt c := by
  obtain ⟨e,m⟩ := L.price_obstruction hn hc unit
  have mst := tourOpt_le hc (tour_of_tree (by omega) hc hx ht.1)
  rw [unit] at mst
  exact max_le h (max_le (by linarith only [mst]) (max_le (L.score_bound hn hc unit)
    (max_le e (max_le m (max_le (sub_le_iff_le_add.mpr (SiteTest.floor_bound (by omega) hc unit ht L))
      (sub_le_iff_le_add.mpr (total_score_le W (by omega) hc unit ht)))))))

variable (C : ChildTrees D)

/-- The second bound is useful when the actual links cost less than
the amount reserved by Proposition 6.1. -/
def pathDebit (β : ℝ) :=
  let links := ((C.fullPrescription K).withMid ∅).links L hc ht
  min (-((R:ℝ)*L.art)) (links.path - pathAt hc links W L.sideCredit β +
    atSites L (Paths.Global.improvement L))

theorem pathDebit_bound (mid : Finset (Fin (C.fullPrescription K).count)) {β : ℝ}
    (price : tourOpt c ≤ β) :
    let links := ((C.fullPrescription K).withMid mid).links L hc ht
    let cost := links.path - pathAt hc links W L.sideCredit (tourOpt c)
    let extra := atSites L (Paths.Global.improvement L)
    cost ≤ -((R:ℝ)*L.art) - extra → cost + extra ≤ pathDebit hc ht W C β := by
  intro links cost extra paid
  refine le_min (le_sub_iff_add_le.mp paid) (add_le_add (sub_le_sub le_rfl ?_) le_rfl)
  apply le_trans _ (pathAt_mono (C.fullPrescription K) L hc ht W L.sideCredit (tourOpt c)
    (empty_subset mid))
  have nn := (Rat.cast_nonneg (K := ℝ)).mpr (by decide +kernel : 0 ≤ Collection.invV)
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_left price (3/2)) nn
  unfold pathAt
  linarith only [h]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.guaranteedSaving_le
#print axioms Reservations.Manuscript.pathDebit_bound
