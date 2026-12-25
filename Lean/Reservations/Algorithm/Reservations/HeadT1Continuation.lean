import Reservations.HeadT1Direction
import Reservations.HeadActive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The continuation term of Eq. head:chain
The mass lost below a child is bounded by the incoming link portion
times the probability that both the parent and child are discarded.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 3800000

theorem suffix_le {m i : ℕ} {M l : ℕ → ℝ} {F : ℝ} (hf : 0 ≤ F) (hn : ∀ j, 0 ≤ M j)
    (h : ∀ j, i ≤ j → l j ≤ (M j - M (j+1))*F) :
    suffixMass m l i ≤ M i*F := by
  calc
    _ ≤ ∑ j ∈ range m, (M (max i j)*F - M (max i (j+1))*F) := by
      refine sum_le_sum fun j _ => ?_
      by_cases h' : i ≤ j
      · rw [ite_eq_left h',max_eq_right h',max_eq_right (by omega : i ≤ j+1),← sub_mul]
        exact h j h'
      rw [ite_eq_right h',max_eq_left (by omega : j ≤ i),max_eq_left (by omega : j+1 ≤ i),sub_self]
    _ ≤ _ := by
      rw [sum_range_sub' (fun j => M (max i j)*F),max_eq_left (Nat.zero_le i)]
      exact sub_le_self _ (mul_nonneg (hn _) hf)

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool)

local notation "D" => cellOf hn C W j b
local notation "m" => Finset.card (sideOf (adjOf C j) b)
local notation "ℓ" => lost hn C L hc hK (T := T) W root j b

include hx in
theorem reach_le (hcl : ¬ Cleared C root j) {i k : ℕ} (hi : i ≤ k) :
    min 1 (max 0 (cutoffOf hn C W root j b k)) ≤
      Child.distribution (Grid.excess x (D i).val) := by
  have hr := reached_free hn C W root j b hcl i
  have hne : (D i).val ≠ univ := fun h => hr (h.symm ▸ mem_univ root)
  have he := sub_nonneg.mpr (hx.2.2 _ ((ofBands d hn).ne _ (D i).property) hne)
  rw [Child.distribution,Grid.excess,ite_eq_right hne]
  refine min_le_min le_rfl (max_le (mul_nonneg (by norm_num) he) ?_)
  have h := chainMin_le (aOf hn C W root j b) hi
  unfold aOf at h
  rw [cutSum_splitPoint_lift root _ hr] at h
  exact h

theorem continued_le (hcl : ¬ Cleared C root j) (i : ℕ) :
    suffixMass m ℓ (i+1) ≤
      linkOut C L hc hK (T := T) j (D i).val (D (i+1)).val *
        Child.distribution (min (Grid.excess x (D i).val) (Grid.excess x (D (i+1)).val)) := by
  let M := fun k => massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j)
    root b (D k).val
  have hm : ∀ k, 0 ≤ M k := fun k => massIn_nonneg _
    (clearedPor_nn C L hc hK (T := T) root j) root b _
  have he (k : ℕ) : 0 ≤ Grid.excess x (D k).val := by
    unfold Grid.excess
    split
    · exact le_rfl
    rename_i hu
    exact sub_nonneg.mpr (hx.2.2 _ ((ofBands d hn).ne _ (D k).property) hu)
  have hf := HeadPole.F_nn (le_min (he i) (he (i+1)))
  have hopp := (sideOf_disjoint (adjOf C j) b).mono_left (cellOf_sub hn C W j b i)
  have ho : M (i+1) ≤ linkOut C L hc hK (T := T) j (D i).val (D (i+1)).val :=
    massIn_le_out _ (clearedPor_le C L hc hK root j)
      (fun e => ((C.fullPrescription T).links L hc hK).nn _ e) root b _ hopp
  refine (suffix_le hf hm ?_).trans (mul_le_mul_of_nonneg_right ho hf)
  intro k hk
  refine mul_le_mul_of_nonneg_left ?_ (stepLoss_nonneg hn C L hc hK (T := T) W root j b k)
  rcases le_total (Grid.excess x (D i).val) (Grid.excess x (D (i+1)).val) with h|h
  · rw [min_eq_left h]
    exact reach_le (hx := hx) hn C W root j b hcl (by omega)
  rw [min_eq_right h]
  exact reach_le (hx := hx) hn C W root j b hcl hk

end Reservations.Laminar.HeadT1
