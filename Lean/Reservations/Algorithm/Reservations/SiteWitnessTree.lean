import Reservations.SiteContactFixed
import Reservations.SiteWitnessPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# One covering tree for the assignments and the direct secondary payments

Each contact is realized on its own edge. The global sum of credits on
these edges is exactly the sum of the local funds at their site prices.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {Z : SiteRequests L} {C : ChildTrees D}

namespace SiteRequests.Selection
variable (H : Z.Selection)

theorem link_bound (j : Z.Index) : Z.mass j ≤ 1 ∧
    Z.mass j ≤ (L.site j.1).link (H.A j).U (H.A j).V := by
  have hd := H.exactPool j
  have hm := sum_le_sum (s := univ) fun e _ => (hd.2.1 e).2.1
  rw [hd.1,allPortion_mass,(H.valid j).1] at hm
  exact le_min_iff.mp hm

def fixed (E : H.plan.Placed C) (i : Fin L.m) :=
  ∑ j : Z.At i, assignedCredit C L (E.edge ⟨i,j⟩)

theorem fixed_eq (E : H.plan.Placed C) :
    chargedAmount C L E.credited = atSites L (H.fixed E) := by
  rw [E.credited_eq,Fintype.sum_sigma]
  unfold atSites fixed
  simp only [mul_sum]
  rfl

theorem actual_portion (E : H.plan.Placed C) (j : Z.Index) :
    ExactDirection (E.paidAdj j) (Z.mass j) (H.portion j) :=
  direction_same (H.valid j).1 ((E.realized j).symm) (H.exactPool j)

theorem fixed_min (E : H.plan.Placed C) (i : Fin L.m) :
    (Sites.σ:ℝ)*(∑ j : Z.At i, Z.mass ⟨i,j⟩) ≤ H.fixed E i := by
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hm := H.link_bound ⟨i,j⟩
  exact E.fixed_floor ⟨i,j⟩ hm.1 hm.2

end SiteRequests.Selection

variable {rx : RationalData x} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ}

theorem witness_cover (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (F : Grid.Blocks L) :
    ∃ (H : (fundedRequests L p q t l w).Selection) (C : ChildTrees D),
      (∀ R, (F.optimized R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ a ∈ E.credited, CreditEdge C L a) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      ∀ j, ExactDirection (E.paidAdj j) ((fundedRequests L p q t l w).mass j) (H.portion j) := by
  obtain ⟨H⟩ := funded_selection full hp hq ht hl hw
  obtain ⟨C,hc,⟨E⟩⟩ := H.plan.covering F.optimized
  exact ⟨H,C,hc,E,E.credited_valid,H.fixed_eq E,H.actual_portion E⟩

end Reservations.Assembly
