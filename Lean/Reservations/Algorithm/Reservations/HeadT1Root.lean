import Reservations.HeadT1Clear
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Clearing at the top of the hierarchy
Root-containing children have the clearing charge 2e. They are
excluded from restoration. Charging the root child at its arrival
price covers every parent, including the top one.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 3000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)


/-- Every region containing the root has a proper child that contains it.
Use the arrival price of this child, including for the top region. -/
theorem root_arrivals (D : Bands c x) :
    2 * (∑ R : D.Region, if root ∈ R.P then R.price else 0) ≤
      chargeTotal hc D.u (roots c root) := by
  have hn (U : Finset (Fin n)) : 0 ≤ rootFee root U := by
    unfold rootFee
    split <;> norm_num
  unfold roots
  rw [cell_sum hc D.u (rootFee root) (by simp [rootFee])]
  calc
    _ ≤ ∑ R : D.Region, ∑ U ∈ R.children, R.price * rootFee root U := by
      rw [mul_sum]
      refine sum_le_sum fun R _ => ?_
      have hnn : ∀ U ∈ R.children, 0 ≤ R.price * rootFee root U :=
        fun U _ => mul_nonneg (D.positive R.level).le (hn U)
      split
      · rename_i hr
        obtain ⟨U,hu,hrU⟩ := R.children_cover hr
        refine le_trans ?_ (single_le_sum hnn hu)
        have hne := (member_info (child_info hc R hu).1).2
        rw [rootFee,ite_eq_left ⟨hrU,hne⟩,mul_comm]
      rw [mul_zero]
      exact sum_nonneg hnn
    _ ≤ _ := by
      rw [sum_children hc D]
      refine sum_le_sum fun U hU => mul_le_mul_of_nonneg_right ?_ (hn U)
      change arrival hc D.u U ≤ lifetime hc D.u U
      rw [← life_price hc (shift_ok D) hU]
      exact le_add_of_nonneg_right (prices_nn hc (shift_ok D) hU).2.2.1

local notation "σ" => sigmaPos C L hc hK root (portionAt (T := T) C L hc hK)

theorem clear_all :
    clearedTotal C L hc hK (T := T) root +
      (∑ U ∈ univ.image (paperTail C (T := T)),
        σ U * restore (cutSum (splitPoint x root) U - 2)) ≤
      2 * chargeTotal hc d.u (roots c root) +
      Grid.bill hc d.u L.removals (rootOrRestore x root) := by
  have h := clearedTotal_le_headClear C L hc hK (T := T) root
  rw [root_bill L hc root] at h
  refine (add_le_add h (restored_le C L hc hK (T := T) root)).trans ?_
  rw [add_assoc]
  refine add_le_add (by linarith only [root_arrivals hc root d]) (le_of_eq ?_)
  unfold Grid.bill
  rw [← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : root ∈ U <;> simp [rootCut,rootOrRestore,refund,hu]

end Reservations.Laminar.HeadT1

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n

theorem mean_le_all (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) :
    mean hc hx C ht hn2 ≤ 2 * chargeTotal hc (𝔇).u (roots c 𝕣) +
      losses hc hx C ht W + Grid.bill hc (𝔇).u (𝕃).removals (HeadT1.rootOrRestore x 𝕣) := by
  refine (mean_le_sharpCells hc hx C ht hn2 W).trans ?_
  have h := HeadT1.clear_all C 𝕃 hc ht (T := K₀) 𝕣
  unfold sharpCells losses
  linarith only [h]

end Reservations.Review.Initial
