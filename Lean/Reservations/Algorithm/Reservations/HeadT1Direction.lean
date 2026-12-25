import Reservations.HeadT1Chain
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Eq. head:chain for the actual initial directions
The original price-weighted loss is exactly the sum of the local,
skipped and continuing terms, at each cell's own grid prices. There is
no inequality in this reindexing.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 4300000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool)

local notation "D" => cellOf hn C W j b
local notation "m" => Finset.card (sideOf (adjOf C j) b)
local notation "ℓ" => lost hn C L hc hK (T := T) W root j b

def chainPrice (i : ℕ) : ℝ :=
  (Column.mu:ℝ)*birth hc d.u (D i).val*ℓ i +
  (rho:ℝ)*skipped hc d.u (D i).val*suffixMass m ℓ i +
  (rho:ℝ)*birth hc d.u (D i).val*suffixMass m ℓ (i+1)

/-- The original price is the arrival price of the first cell. -/
theorem initial_price :
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) =
      arrival hc d.u (D 0).val := by
  have h : (D 0).val ∈ (adjOf C j).parent.children := by
    change sideOf (adjOf C j) b ∈ _
    cases b
    · exact (adjOf C j).left
    exact (adjOf C j).right
  exact (paid_price C L hc hK (T := T) j).trans (child_info hc _ h).2.symm

theorem direction_chain (hcl : ¬ Cleared C root j) :
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) * (∑ i ∈ range m, ℓ i) =
      ∑ i ∈ range m, chainPrice hn C L hc hK (T := T) W root j b i := by
  have hp : ∀ i, arrival hc d.u (D i).val =
      (Column.mu:ℝ)*birth hc d.u (D i).val + (rho:ℝ)*skipped hc d.u (D i).val := by
    intro i
    unfold skipped
    rw [mul_div_cancel₀ _ (by norm_num [rho] : (rho:ℝ) ≠ 0)]
    ring
  exact (congrArg (· * (∑ i ∈ range m, ℓ i)) (initial_price hn C L hc hK (T := T) W j b)).trans
    (telescope ℓ (fun i => arrival hc d.u (D i).val) (fun i => birth hc d.u (D i).val)
      (fun i => skipped hc d.u (D i).val) hp
      (continuation_price hn C L hc hK (T := T) W root j b hcl))

/-- Summation over the actual link directions. -/
theorem reachedLoss_chain :
    reachedLoss hn C L hc hK (T := T) W root =
      ∑ a : Fin (Fintype.card C.Edge), if Cleared C root a then 0 else
        ∑ side : Bool, ∑ i ∈ range (sideOf (adjOf C a) side).card,
          chainPrice hn C L hc hK (T := T) W root a side i := by
  unfold reachedLoss
  refine sum_congr rfl fun a _ => ?_
  split
  · exact rfl
  rename_i h
  exact sum_congr rfl fun side _ => direction_chain hn C L hc hK (T := T) W root a side h

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.reachedLoss_chain
