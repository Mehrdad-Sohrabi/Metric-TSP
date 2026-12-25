import CloudExteriorRanked
import CloudJointFinitePrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Execute a ranked reservation as a finite list of missed tests.
The city count and all labels are checked by the instruction decoder. -/
namespace Reservations.Exterior.Code
open TSPGap RecursiveTSP.Pricing Finset Paper.Cable
open Proposals Exchange Trees
noncomputable section
set_option maxHeartbeats 880000
variable {n : ℕ} {ι : Type} [DecidableEq ι] {F : RecursiveTSP.Pricing.Edges n} {D : Finset ι} {p : ι → Label n}
  {B : ι → Finset (Label n)} {U : ι → Finset (Fin n)} {rank : ι → ℕ}
  {d : Reservations.Prices n} {x : Vec n} {es : Rows} {rows : List Source}

theorem ranked_price (hn : 3 ≤ n) (hd : Reservations.Metric d)
    (hx : x ∈ subtourLP n) (hr : Copies F es)
    (hi : Instructions D p U (allowed U B) rows)
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (hD : ∀ i ∈ D, ¬ (p i).IsDiag)
    (ht : RankedTests F D p B U rank) :
    ∃ h : MetricTSP.IsTour n (Reservations.Price.run (input d,es,rows)),
      cycleCost d h ≤ cost (realCost d) (F + copies D p) + lpCost (realCost d) x / 2 -
        ∑ i ∈ D, realCost d (p i) * (1 - ∑ e ∈ B i, x e) := by
  obtain ⟨h,le⟩ := finite_price hn hd hx hr hi p (fun i => realCost d (p i)) hF hD
    (fun _ _ => le_rfl) ht.2.1 (fun J _ _ => ranked_restore ht J)
  refine ⟨h,le.trans (sub_le_sub_left (sum_le_sum fun i _ => ?_) _)⟩
  rw [mul_sub,mul_one]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (allowed_charge hx i)
    (show 0 ≤ realCost d (p i) from Rat.cast_nonneg.mpr (hd.nonneg _))) _

variable {r : Fin n} {P I C : ι → Shore n}

theorem proposal_price (hn : 3 ≤ n) (hd : Reservations.Metric d)
    (hx : x ∈ subtourLP n) (hr : Copies F es)
    (hi : Instructions D p U (allowed U (fun i => forbidden (P i) (I i) (C i) (U i))) rows)
    (h : Joint x r F D P U I C p) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input d,es,rows)),
      cycleCost d ht ≤ cost (realCost d) (F + copies D p) + lpCost (realCost d) x / 2 -
        ∑ i ∈ D, realCost d (p i) * (1 - (pairSum x (U i) (P i)ᶜ - pairSum x (U i) (I i ∩ C i))) := by
  obtain ⟨level,ord⟩ := h.witness.order hx
  have diag : ∀ i ∈ D, ¬ (p i).IsDiag := fun i hi =>
    (mem_internalEdges.mp (mem_inter.mp (h.links i hi)).2).1
  obtain ⟨ht,price⟩ := ranked_price hn hd hx hr hi h.loopless diag (h.ranked level ord)
  refine ⟨ht,price.trans_eq (congrArg (fun z => cost (realCost d) (F + copies D p) + lpCost (realCost d) x / 2 - z) (sum_congr rfl ?_))⟩
  exact fun i hD => by rw [denied_weight x (h.hierarchy.child i hD) (h.witness.side i hD).off]

end
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.ranked_price
#print axioms Reservations.Exterior.Code.proposal_price
