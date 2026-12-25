import CloudCoverMenu
import CloudCoverFinish
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every witness in the finite menu supplies an executable tour
cost. The proof of success is separate from the running-time proof. -/
namespace Reservations.Paper.DirectedLP
open TSPGap Cover
set_option maxHeartbeats 1400000
set_option maxRecDepth 8150

def SignGuarantee (sign : Signer) : Prop :=
  ∀ {n m : ℕ} (c : Prices n), Metric c → ∀ {u : Grouped} {least : Fin m → Edge n}
    {budget : ℝ}, SignedGroups (realCost c) least budget u →
    ∃ x ∈ sign (input c,u), Selected (realCost c) u x (budget + (Column.debit:ℝ))

def Beats {n : ℕ} (d : Prices n) (y : ℝ) (L : List (List ℕ)) : Prop :=
  ∀ t ∈ L, ∀ ht : MetricTSP.IsTour n t, y ≤ cycleCost d ht

variable {n m : ℕ} {c d : Prices n} {scale y budget : ℝ} {u : Grouped}
    {least : Fin m → Edge n} {sign : Signer} {M : List Grouped}

theorem SignGuarantee.price (ok : SignGuarantee sign) (hn : 3 ≤ n)
    (hc : Metric c) (hd : Metric d) (positive : 0 < scale)
    (units : ∀ e, realCost d e = realCost c e * scale)
    (beat : Beats d y (trySigns sign (input c,M)))
    (hu : u ∈ M) (signed : SignedGroups (realCost c) least budget u) :
    y ≤ (budget + (Column.debit:ℝ))*scale := by
  obtain ⟨x,hx,good⟩ := ok c hc signed
  obtain ⟨ht,value⟩ := good.repair hn hd positive units
  have mem : repairTour (n,u,x) ∈ trySigns sign (input c,M) :=
    List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨x,hx,rfl⟩⟩
  exact (beat _ mem ht).trans value

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.SignGuarantee.price
